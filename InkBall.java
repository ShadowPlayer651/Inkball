import javax.sound.sampled.AudioFormat;
import javax.sound.sampled.AudioSystem;
import javax.sound.sampled.Clip;
import javax.sound.sampled.DataLine;
import javax.swing.JFrame;
import javax.swing.JPanel;
import javax.swing.SwingUtilities;
import javax.swing.Timer;
import java.awt.BasicStroke;
import java.awt.Color;
import java.awt.Cursor;
import java.awt.Dimension;
import java.awt.AlphaComposite;
import java.awt.Font;
import java.awt.FontMetrics;
import java.awt.GradientPaint;
import java.awt.Graphics;
import java.awt.Graphics2D;
import java.awt.GraphicsEnvironment;
import java.awt.Point;
import java.awt.Polygon;
import java.awt.RadialGradientPaint;
import java.awt.RenderingHints;
import java.awt.Toolkit;
import java.awt.event.KeyAdapter;
import java.awt.event.KeyEvent;
import java.awt.event.MouseAdapter;
import java.awt.event.MouseEvent;
import java.awt.geom.Ellipse2D;
import java.awt.geom.Line2D;
import java.awt.geom.Point2D;
import java.awt.image.BufferedImage;
import java.util.ArrayList;
import java.util.Collections;
import java.util.List;
import java.util.Random;

@SuppressWarnings("serial")
public class InkBall extends JPanel {
    private static final int WIDTH = 700, HEIGHT = 660;
    private static final int TILE = 40, DEFAULT_COLS = 15, DEFAULT_ROWS = 12;
    private static final int BOARD_Y = 140;
    private static final int LEVEL_COUNT = 5;
    private static final String AUTHOR = "shxw651";
    private static final double BALL_RADIUS = 9;
    private static final double HOLE_CAPTURE_RADIUS = 11;
    private static final long SINK_DURATION_NANOS = 420_000_000L;
    private static final double INK_MAX = 900;
    private static final double[] CUSTOM_SPEEDS = {0.75, 1.0, 1.25, 1.5, 2.0};
    private static final int[] CUSTOM_TIMES = {0, 30, 60, 120, 180, 300};
    private static final int[] CUSTOM_INK = {300, 600, 900, 1200, 1800, 0};
    private static final double CHAOS_SPEED_MULTIPLIER = 6.0;
    private static final Color BG = new Color(224, 231, 238);
    private static final Color[] PALETTE = {
            new Color(231, 70, 72), new Color(64, 142, 235),
            new Color(60, 190, 105), new Color(238, 112, 28),
            new Color(150, 158, 167)
    };
    private static final String[] COLOR_NAMES = {"RED", "BLUE", "GREEN", "ORANGE", "GRAY"};

    private enum Screen { START, PLAYING, PAUSED, COMPLETE, OVER }
    private enum Difficulty { EASY, NORMAL, HARD, CUSTOM }

    private static final class Ball {
        double x, y, vx, vy;
        double savedVx, savedVy;
        final int sourceColor;
        int color;

        Ball(double x, double y, double vx, double vy, int color) {
            this.x = x;
            this.y = y;
            this.vx = vx;
            this.vy = vy;
            this.sourceColor = color;
            this.color = color;
        }
    }

    private void toggleChaosMode() {
        double velocityScale = chaosMode ? 1.0 / CHAOS_SPEED_MULTIPLIER
                : CHAOS_SPEED_MULTIPLIER;
        chaosMode = !chaosMode;
        for (Ball ball : balls) {
            if (debugMode) {
                ball.savedVx *= velocityScale;
                ball.savedVy *= velocityScale;
            } else {
                ball.vx *= velocityScale;
                ball.vy *= velocityScale;
            }
        }
    }

    private static final class Spawner {
        final int col, row, color;
        final double vx, vy;
        final int count;
        int emitted;
        long nextTime;

        Spawner(int col, int row, int color, double vx, double vy, int count) {
            this.col = col;
            this.row = row;
            this.color = color;
            this.vx = vx;
            this.vy = vy;
            this.count = count;
        }
    }

    private static final class Hole {
        final int col, row, color;

        Hole(int col, int row, int color) {
            this.col = col;
            this.row = row;
            this.color = color;
        }
    }

    private static final class Level {
        final String[] map;
        final Spawner[] spawners;
        final Hole[] holes;
        final int seconds;

        Level(String[] map, int seconds, Spawner[] spawners, Hole[] holes) {
            this.map = map;
            this.seconds = seconds;
            this.spawners = spawners;
            this.holes = holes;
        }
    }

    private static final class Stroke {
        final List<Point> points = new ArrayList<Point>();
    }

    private static final class SinkingBall {
        final int color;
        final double holeX, holeY, startRadius, startAngle;
        long startedAt;
        final boolean mismatch;

        SinkingBall(Ball ball, double holeX, double holeY, long startedAt, boolean mismatch) {
            this.color = ball.color;
            this.holeX = holeX;
            this.holeY = holeY;
            this.startRadius = Math.hypot(ball.x - holeX, ball.y - holeY);
            this.startAngle = Math.atan2(ball.y - holeY, ball.x - holeX);
            this.startedAt = startedAt;
            this.mismatch = mismatch;
        }
    }

    private final List<Ball> balls = new ArrayList<Ball>();
    private final List<SinkingBall> sinkingBalls = new ArrayList<SinkingBall>();
    private final List<Stroke> strokes = new ArrayList<Stroke>();
    private final Timer timer;
    private final SoundFX sounds = new SoundFX();
    private Screen screen = Screen.START;
    private Level currentLevel;
    private int levelIndex, score;
    private long levelStarted, lastTick;
    private double ink = INK_MAX;
    private final int[] deliveredByColor = new int[4];
    private Difficulty difficulty = Difficulty.NORMAL;
    private int customSpeedIndex = 1, customTimeIndex = 3, customBallCount = 1;
    private int customInkIndex = 2;
    private boolean chaosMode;
    private long pauseStartedAt;
    private boolean muted, drawing, debugMode, debugPainting, debugErasing;
    private boolean debugShowHitboxes;
    private boolean debugPlacingColorChanger;
    private int debugSelectedBall, debugBarrierColor = 4;
    private long debugStartedAt;
    private Stroke currentStroke;
    private int lastMouseX, lastMouseY;
    private int COLS = DEFAULT_COLS, ROWS = DEFAULT_ROWS, BOARD_X = 50;
    private int canvasWidth = WIDTH, canvasHeight = HEIGHT;
    private boolean fullscreenMode;
    private Runnable fullscreenToggleAction;
    private boolean showFps;
    private int fpsFrames, displayedFps;
    private long fpsWindowStartedAt;

    @SuppressWarnings("this-escape")
    public InkBall() {
        setBackground(BG);
        setDoubleBuffered(true);
        setFocusable(true);
        setFocusTraversalKeysEnabled(false);
        setCursor(createPenCursor());
        currentLevel = generateCurrentLevel(0);
        installInput();
        timer = new Timer(100, e -> tick());
        timer.setCoalesce(true);
        timer.start();
    }

    private void updateTimerCadence() {
        timer.setDelay(screen == Screen.PLAYING || showFps ? 1 : 100);
    }

    @Override public Dimension getPreferredSize() {
        return new Dimension(canvasWidth, canvasHeight);
    }

    private void setFullscreenMode(boolean enabled, Dimension displaySize) {
        boolean restartPlaying = screen == Screen.PLAYING;
        boolean keepPaused = screen == Screen.PAUSED;
        fullscreenMode = enabled;
        if (enabled) {
            canvasWidth = displaySize.width;
            canvasHeight = displaySize.height;
            COLS = Math.max(DEFAULT_COLS, Math.min(48, (canvasWidth - 80) / TILE));
            ROWS = Math.max(DEFAULT_ROWS, Math.min(30, (canvasHeight - BOARD_Y - 20) / TILE));
            BOARD_X = Math.max(0, (canvasWidth - COLS * TILE) / 2);
        } else {
            canvasWidth = WIDTH;
            canvasHeight = HEIGHT;
            COLS = DEFAULT_COLS;
            ROWS = DEFAULT_ROWS;
            BOARD_X = 50;
        }

        if (restartPlaying || keepPaused) {
            startLevel(levelIndex);
            if (keepPaused) pauseGame();
        } else {
            currentLevel = generateCurrentLevel(levelIndex);
            balls.clear();
            sinkingBalls.clear();
            strokes.clear();
            java.util.Arrays.fill(deliveredByColor, 0);
            ink = gameInkCapacity();
        }
        revalidate();
        repaint();
    }

    private void setFullscreenToggleAction(Runnable action) {
        fullscreenToggleAction = action;
    }

    private static Cursor createPenCursor() {
        if (GraphicsEnvironment.isHeadless())
            return Cursor.getPredefinedCursor(Cursor.CROSSHAIR_CURSOR);
        Toolkit toolkit = Toolkit.getDefaultToolkit();
        Dimension size = toolkit.getBestCursorSize(48, 48);
        if (size.width == 0 || size.height == 0)
            return Cursor.getPredefinedCursor(Cursor.CROSSHAIR_CURSOR);

        BufferedImage image = new BufferedImage(size.width, size.height, BufferedImage.TYPE_INT_ARGB);
        Graphics2D g = image.createGraphics();
        g.setRenderingHint(RenderingHints.KEY_ANTIALIASING, RenderingHints.VALUE_ANTIALIAS_ON);
        g.scale(size.width / 48.0, size.height / 48.0);
        g.setStroke(new BasicStroke(1.2f, BasicStroke.CAP_ROUND, BasicStroke.JOIN_ROUND));

        Polygon shadow = new Polygon(
                new int[]{5, 12, 36, 44, 18}, new int[]{46, 39, 15, 23, 47}, 5);
        g.setColor(new Color(22, 35, 46, 105));
        g.fillPolygon(shadow);

        Polygon nib = new Polygon(new int[]{3, 11, 18}, new int[]{45, 37, 44}, 3);
        g.setColor(new Color(35, 43, 48));
        g.fillPolygon(nib);
        g.setPaint(new GradientPaint(5, 44, new Color(245, 208, 112),
                15, 39, new Color(174, 113, 38)));
        g.fillPolygon(new Polygon(new int[]{5, 11, 16}, new int[]{43, 38, 43}, 3));
        g.setColor(new Color(48, 54, 57));
        g.drawLine(3, 45, 11, 37);
        g.drawLine(11, 37, 18, 44);
        g.setStroke(new BasicStroke(0.8f));
        g.drawLine(5, 43, 11, 39);
        g.drawLine(11, 39, 11, 43);
        g.fill(new Ellipse2D.Double(10, 39, 2, 2));

        Polygon barrel = new Polygon(new int[]{10, 33, 40, 17}, new int[]{37, 14, 21, 44}, 4);
        g.setPaint(new GradientPaint(13, 40, new Color(80, 161, 211),
                37, 17, new Color(24, 71, 111)));
        g.fillPolygon(barrel);
        g.setColor(new Color(25, 42, 56));
        g.drawPolygon(barrel);
        g.setColor(new Color(190, 225, 247));
        g.setStroke(new BasicStroke(1.5f, BasicStroke.CAP_ROUND, BasicStroke.JOIN_ROUND));
        g.drawLine(13, 36, 33, 16);
        g.setColor(new Color(14, 49, 78));
        g.setStroke(new BasicStroke(2.2f, BasicStroke.CAP_ROUND, BasicStroke.JOIN_ROUND));
        g.drawLine(15, 31, 20, 36);
        g.drawLine(18, 28, 23, 33);
        g.drawLine(21, 25, 26, 30);
        g.setColor(new Color(115, 184, 224));
        g.setStroke(new BasicStroke(0.8f));
        g.drawLine(15, 30, 19, 34);
        g.drawLine(18, 27, 22, 31);
        g.drawLine(21, 24, 25, 28);
        g.setColor(new Color(230, 239, 244));
        g.fill(new Ellipse2D.Double(26, 22, 2.2, 2.2));
        g.setColor(new Color(70, 125, 163));
        g.fill(new Ellipse2D.Double(28.5, 19.5, 1.4, 1.4));

        Polygon ferrule = new Polygon(
                new int[]{30, 34, 39, 35}, new int[]{17, 13, 18, 22}, 4);
        g.setPaint(new GradientPaint(31, 18, new Color(245, 247, 244),
                38, 16, new Color(137, 155, 164)));
        g.fillPolygon(ferrule);
        g.setColor(new Color(70, 83, 91));
        g.drawPolygon(ferrule);
        g.setColor(new Color(229, 194, 103));
        g.setStroke(new BasicStroke(1.4f));
        g.drawLine(31, 17, 36, 22);

        Polygon clip = new Polygon(
                new int[]{34, 38, 42, 44, 39}, new int[]{14, 8, 9, 13, 19}, 5);
        g.setPaint(new GradientPaint(36, 10, new Color(248, 250, 248),
                42, 16, new Color(111, 130, 141)));
        g.fillPolygon(clip);
        g.setColor(new Color(47, 64, 75));
        g.setStroke(new BasicStroke(1.0f));
        g.drawPolygon(clip);
        g.setColor(new Color(216, 228, 233));
        g.setStroke(new BasicStroke(1.4f, BasicStroke.CAP_ROUND, BasicStroke.JOIN_ROUND));
        g.drawLine(36, 12, 41, 10);
        g.drawLine(41, 10, 42, 13);
        g.setColor(new Color(30, 57, 75));
        g.fill(new Ellipse2D.Double(41.2, 7.8, 3.2, 3.2));
        g.setColor(new Color(202, 220, 228));
        g.draw(new Ellipse2D.Double(41.2, 7.8, 3.2, 3.2));
        g.dispose();

        Point hotspot = new Point(
                Math.min(size.width - 1, (int) Math.round(3 * size.width / 48.0)),
                Math.min(size.height - 1, (int) Math.round(45 * size.height / 48.0)));
        return toolkit.createCustomCursor(image, hotspot, "Pen");
    }

    private double gameSpeedMultiplier() {
        switch (difficulty) {
            case NORMAL: return 1.15;
            case HARD: return 1.5;
            case CUSTOM: return CUSTOM_SPEEDS[customSpeedIndex];
            case EASY:
            default: return 1.0;
        }
    }

    private int gameTimeLimit() {
        switch (difficulty) {
            case NORMAL: return 120;
            case HARD: return 60;
            case CUSTOM: return CUSTOM_TIMES[customTimeIndex];
            case EASY:
            default: return 0;
        }
    }

    private int gameInkCapacity() {
        if (difficulty == Difficulty.CUSTOM && CUSTOM_INK[customInkIndex] > 0)
            return CUSTOM_INK[customInkIndex];
        return (int) INK_MAX;
    }

    private boolean hasUnlimitedInk() {
        return difficulty == Difficulty.CUSTOM && CUSTOM_INK[customInkIndex] == 0;
    }

    private Level generateCurrentLevel(int index) {
        int customCount = difficulty == Difficulty.CUSTOM ? customBallCount : 0;
        return generateLevel(index, COLS, ROWS, gameSpeedMultiplier(),
                gameTimeLimit(), customCount);
    }

    private static Level generateLevel(int levelIndex, int cols, int rows,
            double speedMultiplier, int timeLimit, int customBallCount) {
        Random random = new Random();
        char[][] map = new char[rows][cols];
        for (int row = 0; row < rows; row++)
            for (int col = 0; col < cols; col++)
                map[row][col] = '.';

        int ballTypes = 4;
        List<Integer> laneRows = chooseLaneRows(random, ballTypes, rows);
        boolean[] reservedRows = new boolean[rows];
        for (int row : laneRows) reservedRows[row] = true;

        List<Spawner> spawners = new ArrayList<Spawner>();
        List<Hole> holes = new ArrayList<Hole>();
        for (int i = 0; i < ballTypes; i++) {
            int row = laneRows.get(i);
            int color = i;
            int count = customBallCount > 0
                    ? customBallCount : levelIndex < 2 ? 1 : 1 + random.nextInt(2);
            double vx = 110 * speedMultiplier;
            double vy = 0;
            spawners.add(new Spawner(1, row, color, vx, vy, count));
            holes.add(new Hole(cols - 2, row, color));
            map[row][4 + random.nextInt(6)] = '#';
        }

        int clusterCount = Math.max(4 + levelIndex * 3, cols * rows / 35 + levelIndex * 3);
        for (int cluster = 0; cluster < clusterCount; cluster++) {
            int width = 1 + random.nextInt(3);
            int height = 1 + random.nextInt(3);
            int startCol = 2 + random.nextInt(cols - width - 3);
            int startRow = 1 + random.nextInt(rows - height - 1);
            for (int row = startRow; row < startRow + height; row++) {
                for (int col = startCol; col < startCol + width; col++) {
                    if (reservedRows[row] || map[row][col] != '.' || random.nextDouble() > 0.72)
                        continue;
                    map[row][col] = random.nextInt(4) == 0
                            ? (char) ('1' + random.nextInt(4)) : '#';
                }
            }
        }

        for (int i = 0; i < levelIndex; i++) {
            for (int attempt = 0; attempt < 30; attempt++) {
                int row = 1 + random.nextInt(rows - 2);
                int col = 2 + random.nextInt(cols - 4);
                if (!reservedRows[row] && map[row][col] == '.') {
                    map[row][col] = (char) ('A' + random.nextInt(4));
                    break;
                }
            }
        }

        String[] mapRows = new String[rows];
        for (int row = 0; row < rows; row++) mapRows[row] = new String(map[row]);
        return new Level(mapRows, timeLimit,
                spawners.toArray(new Spawner[0]), holes.toArray(new Hole[0]));
    }

    private static List<Integer> chooseLaneRows(Random random, int count, int rows) {
        for (int attempt = 0; attempt < 100; attempt++) {
            List<Integer> candidates = new ArrayList<Integer>();
            for (int row = 1; row < rows - 1; row++) candidates.add(row);
            Collections.shuffle(candidates, random);
            List<Integer> selected = new ArrayList<Integer>();
            for (int row : candidates) {
                boolean separated = true;
                for (int selectedRow : selected) {
                    if (Math.abs(row - selectedRow) < 2) {
                        separated = false;
                        break;
                    }
                }
                if (separated) selected.add(row);
                if (selected.size() == count) return selected;
            }
        }
        List<Integer> fallback = new ArrayList<Integer>();
        for (int i = 0; i < count; i++)
            fallback.add(1 + i * (rows - 3) / (count - 1));
        Collections.shuffle(fallback, random);
        return new ArrayList<Integer>(fallback.subList(0, count));
    }

    private void installInput() {
        addMouseListener(new MouseAdapter() {
            @Override public void mousePressed(MouseEvent e) {
                requestFocusInWindow();
                if (e.getButton() == MouseEvent.BUTTON1
                        && e.getX() >= 455 && e.getX() <= 570
                        && e.getY() >= 12 && e.getY() <= 34
                        && fullscreenToggleAction != null) {
                    fullscreenToggleAction.run();
                    return;
                }
                if (screen == Screen.START) {
                    handleStartMenuClick(e);
                    return;
                }
                if (screen == Screen.PAUSED) {
                    handlePauseMenuClick(e);
                    return;
                }
                if (screen != Screen.PLAYING) {
                    advanceScreen();
                    return;
                }
                if (e.getButton() == MouseEvent.BUTTON1
                        && e.getX() >= getWidth() - 142 && e.getX() <= getWidth() - 22
                        && e.getY() >= 39 && e.getY() <= 68) {
                    startLevel(levelIndex);
                    return;
                }
                if (debugMode) {
                    if (e.getButton() == MouseEvent.BUTTON1 && insideBoard(e.getX(), e.getY())) {
                        debugPainting = true;
                        setDebugBarrier(e.getX(), e.getY(), false);
                    } else if (e.getButton() == MouseEvent.BUTTON3 && insideBoard(e.getX(), e.getY())) {
                        debugErasing = true;
                        setDebugBarrier(e.getX(), e.getY(), true);
                    }
                    return;
                }
                if (e.getButton() == MouseEvent.BUTTON3) {
                    clearInk();
                    return;
                }
                if (e.getButton() == MouseEvent.BUTTON1 && insideBoard(e.getX(), e.getY())) {
                    drawing = true;
                    currentStroke = new Stroke();
                    currentStroke.points.add(new Point(e.getX(), e.getY()));
                    strokes.add(currentStroke);
                    lastMouseX = e.getX();
                    lastMouseY = e.getY();
                }
            }

            @Override public void mouseReleased(MouseEvent e) {
                drawing = false;
                currentStroke = null;
                debugPainting = false;
                debugErasing = false;
                ink = gameInkCapacity();
                repaint();
            }
        });
        addMouseMotionListener(new MouseAdapter() {
            @Override public void mouseDragged(MouseEvent e) {
                if (debugMode) {
                    if (debugPainting) setDebugBarrier(e.getX(), e.getY(), false);
                    else if (debugErasing) setDebugBarrier(e.getX(), e.getY(), true);
                    return;
                }
                if (!drawing || currentStroke == null || (ink <= 0 && !hasUnlimitedInk())) return;
                if (!insideBoard(e.getX(), e.getY())) {
                    drawing = false;
                    currentStroke = null;
                    return;
                }
                double dx = e.getX() - lastMouseX, dy = e.getY() - lastMouseY;
                double distance = Math.hypot(dx, dy);
                double allowed = hasUnlimitedInk() ? distance : Math.min(distance, ink);
                if (distance > 0 && allowed > 0) {
                    double ratio = allowed / distance;
                    int x = (int) Math.round(lastMouseX + dx * ratio);
                    int y = (int) Math.round(lastMouseY + dy * ratio);
                    currentStroke.points.add(new Point(x, y));
                    if (!hasUnlimitedInk()) ink -= allowed;
                    lastMouseX = x;
                    lastMouseY = y;
                    if (allowed < distance) {
                        drawing = false;
                        currentStroke = null;
                    }
                    repaint();
                }
            }
        });
        addKeyListener(new KeyAdapter() {
            @Override public void keyPressed(KeyEvent e) {
                if (e.getKeyCode() == KeyEvent.VK_D && e.isControlDown() && e.isShiftDown()) {
                    toggleDebugMode();
                    repaint();
                    return;
                }
                if (e.getKeyCode() == KeyEvent.VK_C && e.isControlDown() && e.isShiftDown()) {
                    if (screen == Screen.PLAYING || screen == Screen.PAUSED) toggleChaosMode();
                    repaint();
                    return;
                }
                if (screen == Screen.START && e.getKeyCode() >= KeyEvent.VK_1
                        && e.getKeyCode() <= KeyEvent.VK_4) {
                    difficulty = Difficulty.values()[e.getKeyCode() - KeyEvent.VK_1];
                    refreshStartPreview();
                    repaint();
                    return;
                }
                if (e.getKeyCode() == KeyEvent.VK_ESCAPE && fullscreenMode && !debugMode
                        && screen != Screen.PAUSED
                        && fullscreenToggleAction != null) {
                    fullscreenToggleAction.run();
                    return;
                }
                if (e.getKeyCode() == KeyEvent.VK_P
                        || (screen == Screen.PAUSED && e.getKeyCode() == KeyEvent.VK_ESCAPE)) {
                    if (screen == Screen.PLAYING && !debugMode) pauseGame();
                    else if (screen == Screen.PAUSED) resumeGame();
                    repaint();
                    return;
                }
                if (debugMode) {
                    switch (e.getKeyCode()) {
                        case KeyEvent.VK_W: moveDebugBall(0, -1); break;
                        case KeyEvent.VK_A: moveDebugBall(-1, 0); break;
                        case KeyEvent.VK_S: moveDebugBall(0, 1); break;
                        case KeyEvent.VK_D: moveDebugBall(1, 0); break;
                        case KeyEvent.VK_TAB:
                            if (!balls.isEmpty()) debugSelectedBall = (debugSelectedBall + 1) % balls.size();
                            break;
                        case KeyEvent.VK_H:
                            debugShowHitboxes = !debugShowHitboxes;
                            break;
                        case KeyEvent.VK_B:
                            debugPlacingColorChanger = false;
                            break;
                        case KeyEvent.VK_C:
                            debugPlacingColorChanger = true;
                            if (debugBarrierColor == 4) debugBarrierColor = 0;
                            break;
                        case KeyEvent.VK_1:
                        case KeyEvent.VK_NUMPAD1: debugBarrierColor = 0; break;
                        case KeyEvent.VK_2:
                        case KeyEvent.VK_NUMPAD2: debugBarrierColor = 1; break;
                        case KeyEvent.VK_3:
                        case KeyEvent.VK_NUMPAD3: debugBarrierColor = 2; break;
                        case KeyEvent.VK_4:
                        case KeyEvent.VK_NUMPAD4: debugBarrierColor = 3; break;
                        case KeyEvent.VK_0:
                        case KeyEvent.VK_NUMPAD0:
                            debugBarrierColor = 4;
                            debugPlacingColorChanger = false;
                            break;
                        case KeyEvent.VK_ESCAPE:
                            toggleDebugMode();
                            break;
                        default:
                            break;
                    }
                    repaint();
                    if (e.getKeyCode() == KeyEvent.VK_W || e.getKeyCode() == KeyEvent.VK_A
                            || e.getKeyCode() == KeyEvent.VK_S || e.getKeyCode() == KeyEvent.VK_D
                            || e.getKeyCode() == KeyEvent.VK_TAB || e.getKeyCode() == KeyEvent.VK_ESCAPE) return;
                }
                switch (e.getKeyCode()) {
                    case KeyEvent.VK_F11:
                        if (fullscreenToggleAction != null) fullscreenToggleAction.run();
                        break;
                    case KeyEvent.VK_F10:
                        showFps = !showFps;
                        fpsFrames = 0;
                        displayedFps = 0;
                        fpsWindowStartedAt = showFps ? System.nanoTime() : 0;
                        updateTimerCadence();
                        break;
                    case KeyEvent.VK_R:
                        if (screen == Screen.PLAYING || screen == Screen.PAUSED
                                || screen == Screen.OVER) startLevel(levelIndex);
                        else {
                            score = 0;
                            startLevel(0);
                        }
                        break;
                    case KeyEvent.VK_SPACE:
                        if (screen == Screen.PLAYING) clearInk();
                        else if (screen != Screen.PLAYING) advanceScreen();
                        break;
                    case KeyEvent.VK_M:
                        muted = !muted;
                        break;
                    case KeyEvent.VK_ENTER:
                        if (screen == Screen.START) startLevel(0);
                        else if (screen == Screen.COMPLETE || screen == Screen.OVER) advanceScreen();
                        break;
                    default:
                        break;
                }
                repaint();
            }
        });
    }

    private java.awt.Rectangle startPanelBounds() {
        int width = 560, height = 410;
        return new java.awt.Rectangle((getWidth() - width) / 2,
                (getHeight() - height) / 2, width, height);
    }

    private java.awt.Rectangle startDifficultyBounds(int index) {
        java.awt.Rectangle panel = startPanelBounds();
        int gap = 6, buttonWidth = (panel.width - 32 - gap * 3) / 4;
        return new java.awt.Rectangle(panel.x + 16 + index * (buttonWidth + gap),
                panel.y + 98, buttonWidth, 48);
    }

    private java.awt.Rectangle customOptionBounds(int index) {
        java.awt.Rectangle panel = startPanelBounds();
        int gap = 6, buttonWidth = (panel.width - 32 - gap * 3) / 4;
        return new java.awt.Rectangle(panel.x + 16 + index * (buttonWidth + gap),
                panel.y + 220, buttonWidth, 76);
    }

    private java.awt.Rectangle startButtonBounds() {
        java.awt.Rectangle panel = startPanelBounds();
        return new java.awt.Rectangle(panel.x + 160, panel.y + 318, 240, 42);
    }

    private void handleStartMenuClick(MouseEvent event) {
        for (int i = 0; i < Difficulty.values().length; i++) {
            if (startDifficultyBounds(i).contains(event.getPoint())) {
                difficulty = Difficulty.values()[i];
                refreshStartPreview();
                repaint();
                return;
            }
        }
        if (difficulty == Difficulty.CUSTOM) {
            for (int i = 0; i < 4; i++) {
                if (customOptionBounds(i).contains(event.getPoint())) {
                    changeCustomOption(i, event.getButton() == MouseEvent.BUTTON3 ? -1 : 1);
                    refreshStartPreview();
                    repaint();
                    return;
                }
            }
        }
        if (event.getButton() == MouseEvent.BUTTON1
                && startButtonBounds().contains(event.getPoint())) startLevel(0);
    }

    private void refreshStartPreview() {
        currentLevel = generateCurrentLevel(0);
        java.util.Arrays.fill(deliveredByColor, 0);
    }

    private void changeCustomOption(int option, int direction) {
        switch (option) {
            case 0:
                customSpeedIndex = Math.floorMod(customSpeedIndex + direction, CUSTOM_SPEEDS.length);
                break;
            case 1:
                customTimeIndex = Math.floorMod(customTimeIndex + direction, CUSTOM_TIMES.length);
                break;
            case 2:
                customBallCount = 1 + Math.floorMod(customBallCount - 1 + direction, 5);
                break;
            case 3:
                customInkIndex = Math.floorMod(customInkIndex + direction, CUSTOM_INK.length);
                break;
            default:
                break;
        }
    }

    private java.awt.Rectangle pausePanelBounds() {
        int width = 440, height = 260;
        return new java.awt.Rectangle((getWidth() - width) / 2,
                (getHeight() - height) / 2, width, height);
    }

    private java.awt.Rectangle pauseButtonBounds(int index) {
        java.awt.Rectangle panel = pausePanelBounds();
        return new java.awt.Rectangle(panel.x + 16 + index * 138, panel.y + 142, 128, 42);
    }

    private void handlePauseMenuClick(MouseEvent event) {
        if (event.getButton() != MouseEvent.BUTTON1) return;
        if (pauseButtonBounds(0).contains(event.getPoint())) {
            resumeGame();
        } else if (pauseButtonBounds(1).contains(event.getPoint())) {
            startLevel(levelIndex);
        } else if (pauseButtonBounds(2).contains(event.getPoint())) {
            screen = Screen.START;
            score = 0;
            balls.clear();
            sinkingBalls.clear();
            strokes.clear();
            currentLevel = generateCurrentLevel(0);
            levelIndex = 0;
            java.util.Arrays.fill(deliveredByColor, 0);
            pauseStartedAt = 0;
            updateTimerCadence();
        }
        repaint();
    }

    private void pauseGame() {
        if (screen != Screen.PLAYING || debugMode) return;
        pauseStartedAt = System.nanoTime();
        screen = Screen.PAUSED;
        drawing = false;
        currentStroke = null;
        updateTimerCadence();
        repaint();
    }

    private void resumeGame() {
        if (screen != Screen.PAUSED) return;
        long now = System.nanoTime();
        long paused = now - pauseStartedAt;
        levelStarted += paused;
        lastTick = now;
        for (Spawner spawner : currentLevel.spawners) spawner.nextTime += paused;
        for (SinkingBall ball : sinkingBalls) ball.startedAt += paused;
        pauseStartedAt = 0;
        screen = Screen.PLAYING;
        updateTimerCadence();
        repaint();
    }

    private boolean insideBoard(int x, int y) {
        return x >= BOARD_X && x <= BOARD_X + COLS * TILE
                && y >= BOARD_Y && y <= BOARD_Y + ROWS * TILE;
    }

    private void toggleDebugMode() {
        if (screen != Screen.PLAYING) return;
        long now = System.nanoTime();
        if (!debugMode) {
            debugMode = true;
            debugStartedAt = now;
            debugSelectedBall = 0;
            drawing = false;
            currentStroke = null;
            for (Ball ball : balls) {
                ball.savedVx = ball.vx;
                ball.savedVy = ball.vy;
                ball.vx = 0;
                ball.vy = 0;
            }
        } else {
            long paused = now - debugStartedAt;
            debugMode = false;
            levelStarted += paused;
            lastTick = now;
            for (Spawner spawner : currentLevel.spawners) spawner.nextTime += paused;
            for (Ball ball : balls) {
                ball.vx = ball.savedVx;
                ball.vy = ball.savedVy;
            }
            for (SinkingBall ball : sinkingBalls) ball.startedAt += paused;
            debugStartedAt = 0;
            debugPainting = false;
            debugErasing = false;
        }
    }

    private void moveDebugBall(int dx, int dy) {
        if (balls.isEmpty()) return;
        debugSelectedBall = Math.max(0, Math.min(debugSelectedBall, balls.size() - 1));
        Ball ball = balls.get(debugSelectedBall);
        ball.x = clamp(ball.x + dx * 8, BOARD_X + BALL_RADIUS,
                BOARD_X + COLS * TILE - BALL_RADIUS);
        ball.y = clamp(ball.y + dy * 8, BOARD_Y + BALL_RADIUS,
                BOARD_Y + ROWS * TILE - BALL_RADIUS);
    }

    private void setDebugBarrier(int mouseX, int mouseY, boolean erase) {
        if (!insideBoard(mouseX, mouseY)) return;
        int col = Math.min(COLS - 1, (mouseX - BOARD_X) / TILE);
        int row = Math.min(ROWS - 1, (mouseY - BOARD_Y) / TILE);
        for (Spawner spawner : currentLevel.spawners)
            if (spawner.col == col && spawner.row == row) return;
        for (Hole hole : currentLevel.holes)
            if (hole.col == col && hole.row == row) return;
        StringBuilder mapRow = new StringBuilder(currentLevel.map[row]);
        char existing = mapRow.charAt(col);
        if (erase) {
            if (existing != '#' && (existing < '1' || existing > '4')
                    && (existing < 'A' || existing > 'D')) return;
            mapRow.setCharAt(col, '.');
        } else {
            char barrier = debugPlacingColorChanger
                    ? (char) ('A' + debugBarrierColor)
                    : debugBarrierColor == 4 ? '#' : (char) ('1' + debugBarrierColor);
            if (existing == barrier) return;
            mapRow.setCharAt(col, barrier);
        }
        currentLevel.map[row] = mapRow.toString();
        repaint();
    }

    private void advanceScreen() {
        if (screen == Screen.START) {
            score = 0;
            startLevel(0);
        }
        else if (screen == Screen.COMPLETE) {
            if (levelIndex + 1 < LEVEL_COUNT) startLevel(levelIndex + 1);
            else {
                levelIndex = 0;
                currentLevel = generateCurrentLevel(0);
                strokes.clear();
                java.util.Arrays.fill(deliveredByColor, 0);
                ink = gameInkCapacity();
                screen = Screen.START;
            }
        } else if (screen == Screen.OVER) startLevel(levelIndex);
        repaint();
    }

    private void startLevel(int index) {
        levelIndex = Math.max(0, Math.min(index, LEVEL_COUNT - 1));
        currentLevel = generateCurrentLevel(levelIndex);
        balls.clear();
        sinkingBalls.clear();
        java.util.Arrays.fill(deliveredByColor, 0);
        strokes.clear();
        drawing = false;
        currentStroke = null;
        debugMode = false;
        debugStartedAt = 0;
        debugPainting = false;
        debugErasing = false;
        debugSelectedBall = 0;
        debugShowHitboxes = false;
        debugPlacingColorChanger = false;
        debugBarrierColor = 4;
        ink = gameInkCapacity();
        pauseStartedAt = 0;
        Level level = currentLevel;
        long now = System.nanoTime();
        for (Spawner spawner : level.spawners) {
            spawner.emitted = 0;
            spawner.nextTime = now + 250_000_000L;
        }
        levelStarted = now;
        lastTick = now;
        screen = Screen.PLAYING;
        updateTimerCadence();
        repaint();
    }

    private void clearInk() {
        strokes.clear();
        drawing = false;
        currentStroke = null;
        repaint();
    }

    private void tick() {
        Screen previousScreen = screen;
        long now = System.nanoTime();
        if (screen == Screen.PLAYING && !debugMode) {
            double elapsed = Math.min(0.05, (now - lastTick) / 1_000_000_000.0);
            lastTick = now;
            Level level = currentLevel;
            long elapsedNanos = now - levelStarted;
            if (level.seconds > 0 && elapsedNanos >= level.seconds * 1_000_000_000L) {
                screen = Screen.OVER;
            } else {
                emitBalls(now, level);
                int substeps = 6;
                for (Ball ball : balls) {
                    int needed = (int) Math.ceil(Math.hypot(ball.vx, ball.vy) * elapsed
                            / (BALL_RADIUS * 0.75));
                    substeps = Math.max(substeps, Math.min(96, needed));
                }
                double subDt = elapsed / substeps;
                for (int step = 0; step < substeps; step++) {
                    for (int i = balls.size() - 1; i >= 0; i--)
                        moveBall(balls.get(i), subDt, level, now);
                    resolveBallCollisions();
                }
                updateSinkingBalls(now);
                if (screen == Screen.PLAYING && allBallsDelivered(level)) {
                    screen = Screen.COMPLETE;
                    sounds.play(3, muted);
                }
            }
        }
        if (screen != previousScreen) updateTimerCadence();
        if (screen == Screen.PLAYING || showFps || screen != previousScreen) repaint();
    }

    private void emitBalls(long now, Level level) {
        for (Spawner s : level.spawners) {
            if (s.emitted < s.count && now >= s.nextTime) {
                double x = BOARD_X + (s.col + 0.5) * TILE;
                double y = BOARD_Y + (s.row + 0.5) * TILE;
                double chaosScale = chaosMode ? CHAOS_SPEED_MULTIPLIER : 1;
                balls.add(new Ball(x, y, s.vx * chaosScale, s.vy * chaosScale, s.color));
                s.emitted++;
                s.nextTime = now + 1_150_000_000L;
                sounds.play(0, muted);
            }
        }
    }

    private boolean allBallsDelivered(Level level) {
        if (!balls.isEmpty() || !sinkingBalls.isEmpty()) return false;
        for (Spawner s : level.spawners) if (s.emitted < s.count) return false;
        return true;
    }

    private void resolveBallCollisions() {
        double diameter = BALL_RADIUS * 2;
        double diameterSquared = diameter * diameter;
        for (int i = 0; i < balls.size(); i++) {
            Ball first = balls.get(i);
            for (int j = i + 1; j < balls.size(); j++) {
                Ball second = balls.get(j);
                double dx = second.x - first.x;
                double dy = second.y - first.y;
                double distanceSquared = dx * dx + dy * dy;
                if (distanceSquared >= diameterSquared) continue;

                double distance = Math.sqrt(distanceSquared);
                double nx, ny;
                if (distance > 1e-8) {
                    nx = dx / distance;
                    ny = dy / distance;
                } else {
                    double relativeSpeed = Math.hypot(second.vx - first.vx, second.vy - first.vy);
                    if (relativeSpeed > 1e-8) {
                        nx = (first.vx - second.vx) / relativeSpeed;
                        ny = (first.vy - second.vy) / relativeSpeed;
                    } else {
                        nx = 1;
                        ny = 0;
                    }
                    distance = 0;
                }

                double overlap = diameter - distance;
                first.x -= nx * overlap * 0.5;
                first.y -= ny * overlap * 0.5;
                second.x += nx * overlap * 0.5;
                second.y += ny * overlap * 0.5;

                double relativeNormalSpeed = (second.vx - first.vx) * nx
                        + (second.vy - first.vy) * ny;
                if (relativeNormalSpeed < 0) {
                    first.vx += relativeNormalSpeed * nx;
                    first.vy += relativeNormalSpeed * ny;
                    second.vx -= relativeNormalSpeed * nx;
                    second.vy -= relativeNormalSpeed * ny;
                    bounce();
                }
            }
        }
    }

    private void moveBall(Ball ball, double dt, Level level, long now) {
        ball.x += ball.vx * dt;
        ball.y += ball.vy * dt;
        double left = BOARD_X + BALL_RADIUS, right = BOARD_X + COLS * TILE - BALL_RADIUS;
        double top = BOARD_Y + BALL_RADIUS, bottom = BOARD_Y + ROWS * TILE - BALL_RADIUS;
        if (ball.x < left) { ball.x = left; ball.vx = Math.abs(ball.vx); bounce(); }
        if (ball.x > right) { ball.x = right; ball.vx = -Math.abs(ball.vx); bounce(); }
        if (ball.y < top) { ball.y = top; ball.vy = Math.abs(ball.vy); bounce(); }
        if (ball.y > bottom) { ball.y = bottom; ball.vy = -Math.abs(ball.vy); bounce(); }

        if (collideBlocks(ball, level)) bounce();
        if (collideInk(ball)) return;

        for (Hole hole : level.holes) {
            double hx = BOARD_X + (hole.col + 0.5) * TILE;
            double hy = BOARD_Y + (hole.row + 0.5) * TILE;
            double dx = hx - ball.x, dy = hy - ball.y;
            double distance = Math.hypot(dx, dy);
            if (distance < 31 && distance > 0) {
                ball.vx += dx / distance * 100 * dt;
                ball.vy += dy / distance * 100 * dt;
            }
            if (distance < HOLE_CAPTURE_RADIUS) {
                balls.remove(ball);
                boolean mismatch = hole.color != ball.color;
                sinkingBalls.add(new SinkingBall(ball, hx, hy, now, mismatch));
                if (!mismatch) {
                    score += 100;
                    deliveredByColor[ball.sourceColor]++;
                    ink = Math.min(gameInkCapacity(), ink + 100);
                    sounds.play(2, muted);
                } else {
                    sounds.play(3, muted);
                }
                return;
            }
        }
        applyColorChanger(ball, level);
    }

    private void updateSinkingBalls(long now) {
        for (int i = sinkingBalls.size() - 1; i >= 0; i--) {
            SinkingBall sinkingBall = sinkingBalls.get(i);
            if (now - sinkingBall.startedAt >= SINK_DURATION_NANOS) {
                sinkingBalls.remove(i);
                if (sinkingBall.mismatch) screen = Screen.OVER;
            }
        }
    }

    private boolean collideBlocks(Ball ball, Level level) {
        boolean collided = false;
        int minCol = Math.max(0, (int) ((ball.x - BOARD_X - BALL_RADIUS) / TILE));
        int maxCol = Math.min(COLS - 1, (int) ((ball.x - BOARD_X + BALL_RADIUS) / TILE));
        int minRow = Math.max(0, (int) ((ball.y - BOARD_Y - BALL_RADIUS) / TILE));
        int maxRow = Math.min(ROWS - 1, (int) ((ball.y - BOARD_Y + BALL_RADIUS) / TILE));
        for (int row = minRow; row <= maxRow; row++) {
            for (int col = minCol; col <= maxCol; col++) {
                char tile = level.map[row].charAt(col);
                int blockColor = blockColor(tile);
                if (blockColor == -1 || (blockColor >= 0 && blockColor != 4
                        && blockColor == ball.color))
                    continue;
                double x1 = BOARD_X + col * TILE, y1 = BOARD_Y + row * TILE;
                double closestX = clamp(ball.x, x1, x1 + TILE);
                double closestY = clamp(ball.y, y1, y1 + TILE);
                double dx = ball.x - closestX, dy = ball.y - closestY;
                double d2 = dx * dx + dy * dy;
                if (d2 >= BALL_RADIUS * BALL_RADIUS) continue;
                if (d2 > 0.0001) {
                    double d = Math.sqrt(d2);
                    double nx = dx / d, ny = dy / d;
                    double dot = ball.vx * nx + ball.vy * ny;
                    if (dot < 0) {
                        ball.vx -= 2 * dot * nx;
                        ball.vy -= 2 * dot * ny;
                    }
                    ball.x = closestX + nx * (BALL_RADIUS + 0.2);
                    ball.y = closestY + ny * (BALL_RADIUS + 0.2);
                } else {
                    double dl = ball.x - x1, dr = x1 + TILE - ball.x;
                    double dt = ball.y - y1, db = y1 + TILE - ball.y;
                    double min = Math.min(Math.min(dl, dr), Math.min(dt, db));
                    if (min == dl) { ball.x = x1 - BALL_RADIUS; ball.vx = -Math.abs(ball.vx); }
                    else if (min == dr) { ball.x = x1 + TILE + BALL_RADIUS; ball.vx = Math.abs(ball.vx); }
                    else if (min == dt) { ball.y = y1 - BALL_RADIUS; ball.vy = -Math.abs(ball.vy); }
                    else { ball.y = y1 + TILE + BALL_RADIUS; ball.vy = Math.abs(ball.vy); }
                }
                collided = true;
            }
        }
        return collided;
    }

    // -1 is empty; colored blocks pass their matching ball, and gray blocks block every color.
    private int blockColor(char tile) {
        if (tile == '#') return 4;
        if (tile >= '1' && tile <= '4') return tile - '1';
        return -1;
    }

    private void applyColorChanger(Ball ball, Level level) {
        int col = (int) ((ball.x - BOARD_X) / TILE);
        int row = (int) ((ball.y - BOARD_Y) / TILE);
        if (col < 0 || col >= COLS || row < 0 || row >= ROWS) return;
        char tile = level.map[row].charAt(col);
        if (tile >= 'A' && tile <= 'D') {
            int newColor = tile - 'A';
            if (ball.color != newColor) {
                ball.color = newColor;
                sounds.play(1, muted);
            }
        }
    }

    private boolean collideInk(Ball ball) {
        for (int i = 0; i < strokes.size(); i++) {
            Stroke stroke = strokes.get(i);
            for (int j = 1; j < stroke.points.size(); j++) {
                Point a = stroke.points.get(j - 1), b = stroke.points.get(j);
                double dx = b.x - a.x, dy = b.y - a.y;
                double length2 = dx * dx + dy * dy;
                if (length2 == 0) continue;
                double t = clamp(((ball.x - a.x) * dx + (ball.y - a.y) * dy) / length2, 0, 1);
                double cx = a.x + t * dx, cy = a.y + t * dy;
                double nx = ball.x - cx, ny = ball.y - cy;
                double distance = Math.hypot(nx, ny);
                if (distance >= BALL_RADIUS + 2) continue;
                if (distance < 0.001) {
                    double length = Math.sqrt(length2);
                    nx = -dy / length;
                    ny = dx / length;
                    if (ball.vx * nx + ball.vy * ny > 0) { nx = -nx; ny = -ny; }
                } else {
                    nx /= distance;
                    ny /= distance;
                }
                double dot = ball.vx * nx + ball.vy * ny;
                if (dot < 0) {
                    ball.vx -= 2 * dot * nx;
                    ball.vy -= 2 * dot * ny;
                }
                ball.x = cx + nx * (BALL_RADIUS + 2.2);
                ball.y = cy + ny * (BALL_RADIUS + 2.2);
                strokes.remove(i);
                sounds.play(1, muted);
                return true;
            }
        }
        return false;
    }

    private void bounce() {
        sounds.play(1, muted);
    }

    private static double clamp(double value, double min, double max) {
        return Math.max(min, Math.min(max, value));
    }

    @Override public void paint(Graphics graphics) {
        super.paint(graphics);
        Toolkit.getDefaultToolkit().sync();
    }

    @Override protected void paintComponent(Graphics graphics) {
        super.paintComponent(graphics);
        long now = System.nanoTime();
        if (showFps) updateFps(now);
        Graphics2D g = (Graphics2D) graphics.create();
        g.setRenderingHint(RenderingHints.KEY_ANTIALIASING, RenderingHints.VALUE_ANTIALIAS_ON);
        g.setRenderingHint(RenderingHints.KEY_RENDERING, RenderingHints.VALUE_RENDER_QUALITY);
        drawHud(g);
        drawBoard(g);
        drawObjects(g);
        if (screen != Screen.PLAYING) drawOverlay(g);
        if (showFps) drawFps(g);
        g.dispose();
    }

    private void updateFps(long now) {
        if (fpsWindowStartedAt == 0) fpsWindowStartedAt = now;
        fpsFrames++;
        long elapsed = now - fpsWindowStartedAt;
        if (elapsed >= 1_000_000_000L) {
            displayedFps = (int) Math.round(fpsFrames * 1_000_000_000.0 / elapsed);
            fpsFrames = 0;
            fpsWindowStartedAt = now;
        }
    }

    private void drawFps(Graphics2D g) {
        String label = "FPS: " + (displayedFps == 0 ? "..." : displayedFps);
        g.setFont(new Font("Monospaced", Font.BOLD, 12));
        FontMetrics metrics = g.getFontMetrics();
        int x = Math.max(8, getWidth() - metrics.stringWidth(label) - 12);
        int y = 101;
        g.setColor(new Color(24, 39, 52, 205));
        g.fillRoundRect(x - 6, y - 15, metrics.stringWidth(label) + 12, 21, 6, 6);
        g.setColor(Color.WHITE);
        g.drawString(label, x, y);
    }

    private void drawHud(Graphics2D g) {
        g.setPaint(new GradientPaint(0, 0, new Color(231, 240, 249), 0, 78, new Color(195, 215, 233)));
        g.fillRect(0, 0, getWidth(), 82);
        g.setColor(new Color(104, 137, 167));
        g.drawLine(0, 81, getWidth(), 81);
        g.setColor(new Color(29, 54, 77));
        g.setFont(new Font("Tahoma", Font.BOLD, 18));
        g.drawString("InkBall", 18, 27);
        g.setFont(new Font("Tahoma", Font.PLAIN, 13));
        g.drawString("Level " + (levelIndex + 1) + " of " + LEVEL_COUNT, 122, 26);
        g.drawString("Score: " + score, 252, 26);
        long remaining = currentLevel.seconds == 0 ? 0
                : screen == Screen.PLAYING || screen == Screen.PAUSED
                    ? Math.max(0, currentLevel.seconds
                        - ((debugMode ? debugStartedAt
                            : screen == Screen.PAUSED ? pauseStartedAt : System.nanoTime())
                            - levelStarted) / 1_000_000_000L)
                    : currentLevel.seconds;
        g.drawString(currentLevel.seconds == 0 ? "Time: No limit"
                : String.format("Time: %02d:%02d", remaining / 60, remaining % 60), 365, 26);
        g.setFont(new Font("Tahoma", Font.PLAIN, 12));
        g.setColor(new Color(40, 61, 79));
        boolean unlimitedInk = hasUnlimitedInk();
        g.drawString(unlimitedInk ? "Ink: Unlimited" : "Ink", 20, 59);
        int barX = unlimitedInk ? 126 : 56;
        int barW = unlimitedInk ? 110 : 180;
        int barY = 49, barH = 15;
        g.setColor(Color.WHITE);
        g.fillRect(barX, barY, barW, barH);
        g.setColor(new Color(104, 124, 142));
        g.drawRect(barX, barY, barW, barH);
        g.setColor(new Color(28, 102, 158));
        g.fillRect(barX + 2, barY + 2,
                (int) ((barW - 4) * ink / gameInkCapacity()), barH - 4);
        g.setColor(new Color(40, 61, 79));
        g.drawString(debugMode ? "DEBUG: " + COLOR_NAMES[debugBarrierColor]
                    + (debugShowHitboxes ? " | HITBOXES ON" : "")
                : "Draw with left mouse  |  Space/right-click: clear", 255, 58);
        g.drawString("Mode: " + difficulty.name(), 20, 77);
        g.drawString("F10: FPS counter  |  P: pause", 255, 77);
        if (chaosMode) {
            g.setFont(new Font("Tahoma", Font.BOLD, 11));
            g.setColor(new Color(178, 45, 37));
            g.drawString("CHAOS x6 ON", 465, 77);
        }
        if (debugMode) {
            g.setFont(new Font("Tahoma", Font.PLAIN, 9));
            g.setColor(new Color(142, 55, 39));
            g.drawString("Map editor: B block | C changer | 1-4 color / 0 gray | drag place | right-drag erase",
                    BOARD_X, 120);
            g.drawString("WASD move ball | Tab select | H hitbox | Ctrl+Shift+D exit editor",
                    BOARD_X, 132);
        }
        drawProgressIndicators(g);
        g.drawString(fullscreenMode ? "Windowed (F11)" : "Fullscreen (F11)", 462, 26);
        g.drawString(muted ? "M: sound off" : "M: sound on", getWidth() - 118, 26);
        int restartX = getWidth() - 142;
        g.setColor(new Color(250, 252, 254));
        g.fillRect(restartX, 39, 120, 29);
        g.setColor(new Color(83, 106, 126));
        g.drawRect(restartX, 39, 120, 29);
        g.setColor(new Color(45, 65, 83));
        g.setFont(new Font("Tahoma", Font.PLAIN, 12));
        drawCentered(g, "Restart level", restartX + 60, 58);
    }

    private void drawProgressIndicators(Graphics2D g) {
        int groupWidth = COLS * TILE / 4;
        for (int color = 0; color < 4; color++) {
            int total = 0;
            for (Spawner spawner : currentLevel.spawners)
                if (spawner.color == color) total += spawner.count;
            int cardWidth = Math.min(groupWidth - 8, 220);
            int cardX = BOARD_X + color * groupWidth + (groupWidth - cardWidth) / 2;
            int cardY = 88, cardHeight = 42;
            Color base = PALETTE[color];
            g.setColor(new Color(base.getRed(), base.getGreen(), base.getBlue(), 24));
            g.fillRoundRect(cardX, cardY, cardWidth, cardHeight, 10, 10);
            g.setColor(new Color(base.getRed(), base.getGreen(), base.getBlue(), 125));
            g.drawRoundRect(cardX, cardY, cardWidth, cardHeight, 10, 10);

            String label = COLOR_NAMES[color] + "  "
                    + Math.min(deliveredByColor[color], total) + " / " + total;
            g.setFont(new Font("Tahoma", Font.BOLD, 13));
            g.setColor(base.darker());
            drawCentered(g, label, cardX + cardWidth / 2, cardY + 16);

            int done = Math.min(deliveredByColor[color], total);
            int markerSize = 16, markerGap = 5;
            int markersWidth = total * markerSize + Math.max(0, total - 1) * markerGap;
            int markerX = cardX + (cardWidth - markersWidth) / 2;
            for (int i = 0; i < total; i++) {
                int px = markerX + i * (markerSize + markerGap);
                if (i < done) {
                    Point2D focus = new Point2D.Double(px + 5, 113);
                    g.setPaint(new RadialGradientPaint(focus, 14,
                            new float[]{0f, 1f},
                            new Color[]{Color.WHITE, base.darker()}));
                    g.fill(new Ellipse2D.Double(px, 109, markerSize, markerSize));
                } else {
                    g.setColor(new Color(base.getRed(), base.getGreen(), base.getBlue(), 55));
                    g.fill(new Ellipse2D.Double(px, 109, markerSize, markerSize));
                    g.setColor(base.darker());
                    g.setStroke(new BasicStroke(1.3f));
                    g.draw(new Ellipse2D.Double(px, 109, markerSize, markerSize));
                }
            }
        }
    }

    private void drawBoard(Graphics2D g) {
        int bw = COLS * TILE, bh = ROWS * TILE;
        g.setColor(new Color(120, 139, 155));
        g.fillRect(BOARD_X - 4, BOARD_Y - 4, bw + 8, bh + 8);
        g.setColor(new Color(60, 85, 107));
        g.drawRect(BOARD_X - 4, BOARD_Y - 4, bw + 8, bh + 8);
        g.setColor(new Color(245, 248, 251));
        g.fillRect(BOARD_X, BOARD_Y, bw, bh);
        g.setColor(new Color(193, 205, 215));
        for (int col = 0; col <= COLS; col++)
            g.drawLine(BOARD_X + col * TILE, BOARD_Y, BOARD_X + col * TILE, BOARD_Y + bh);
        for (int row = 0; row <= ROWS; row++)
            g.drawLine(BOARD_X, BOARD_Y + row * TILE, BOARD_X + bw, BOARD_Y + row * TILE);

        Level level = currentLevel;
        for (int row = 0; row < ROWS; row++) for (int col = 0; col < COLS; col++) {
            char tile = level.map[row].charAt(col);
            if (tile == '.') continue;
            int x = BOARD_X + col * TILE, y = BOARD_Y + row * TILE;
            if (tile == '#' || (tile >= '1' && tile <= '4')) {
                int color = tile == '#' ? 4 : tile - '1';
                g.setColor(PALETTE[color]);
                g.fillRect(x + 3, y + 3, TILE - 6, TILE - 6);
                g.setColor(PALETTE[color].brighter());
                g.drawLine(x + 3, y + 3, x + TILE - 4, y + 3);
                g.drawLine(x + 3, y + 3, x + 3, y + TILE - 4);
                g.setColor(PALETTE[color].darker());
                g.drawLine(x + TILE - 4, y + 3, x + TILE - 4, y + TILE - 4);
                g.drawLine(x + 3, y + TILE - 4, x + TILE - 4, y + TILE - 4);
            } else if (tile >= 'A' && tile <= 'D') {
                int color = tile - 'A';
                g.setColor(new Color(PALETTE[color].getRed(), PALETTE[color].getGreen(),
                        PALETTE[color].getBlue(), 70));
                g.fillRoundRect(x + 3, y + 3, TILE - 6, TILE - 6, 8, 8);
                g.setColor(PALETTE[color].brighter());
                g.setFont(new Font("SansSerif", Font.BOLD, 16));
                g.drawString("↻", x + 13, y + 25);
            }
        }

        for (Hole hole : level.holes) drawHole(g, BOARD_X + (hole.col + 0.5) * TILE,
                BOARD_Y + (hole.row + 0.5) * TILE, hole.color);
        long markerTime = debugMode ? debugStartedAt
                : screen == Screen.PAUSED ? pauseStartedAt : System.nanoTime();
        double fade = clamp(1 - Math.max(0,
                markerTime - levelStarted - 5_000_000_000L) / 1_000_000_000.0, 0, 1);
        if (fade > 0) {
            Graphics2D markers = (Graphics2D) g.create();
            markers.setComposite(AlphaComposite.getInstance(AlphaComposite.SRC_OVER, (float) fade));
            for (Spawner s : level.spawners) {
                double cx = BOARD_X + (s.col + 0.5) * TILE, cy = BOARD_Y + (s.row + 0.5) * TILE;
                markers.setColor(new Color(255, 255, 255, 35));
                markers.fill(new Ellipse2D.Double(cx - 16, cy - 16, 32, 32));
                markers.setColor(PALETTE[s.color]);
                markers.setStroke(new BasicStroke(2));
                markers.draw(new Ellipse2D.Double(cx - 13, cy - 13, 26, 26));
                markers.fill(new Ellipse2D.Double(cx - 5, cy - 5, 10, 10));
            }
            markers.dispose();
        }
    }

    private void drawHole(Graphics2D g, double cx, double cy, int color) {
        float radius = 16;
        g.setColor(PALETTE[color].darker());
        g.fill(new Ellipse2D.Double(cx - radius, cy - radius, radius * 2, radius * 2));
        g.setColor(PALETTE[color]);
        g.fill(new Ellipse2D.Double(cx - 13, cy - 13, 26, 26));
        g.setColor(new Color(245, 248, 251));
        g.fill(new Ellipse2D.Double(cx - 8, cy - 8, 16, 16));
        g.setColor(PALETTE[color].darker());
        g.setStroke(new BasicStroke(1.4f));
        g.draw(new Ellipse2D.Double(cx - radius, cy - radius, radius * 2, radius * 2));
        g.draw(new Ellipse2D.Double(cx - 8, cy - 8, 16, 16));
    }

    private void drawObjects(Graphics2D g) {
        g.setStroke(new BasicStroke(4, BasicStroke.CAP_ROUND, BasicStroke.JOIN_ROUND));
        g.setColor(new Color(0, 0, 0, 120));
        for (Stroke stroke : strokes) {
            for (int i = 1; i < stroke.points.size(); i++) {
                Point a = stroke.points.get(i - 1), b = stroke.points.get(i);
                g.draw(new Line2D.Double(a.x + 1, a.y + 2, b.x + 1, b.y + 2));
            }
        }
        g.setColor(new Color(8, 11, 14));
        for (Stroke stroke : strokes) {
            for (int i = 1; i < stroke.points.size(); i++) {
                Point a = stroke.points.get(i - 1), b = stroke.points.get(i);
                g.draw(new Line2D.Double(a.x, a.y, b.x, b.y));
            }
            if (stroke.points.size() == 1) {
                Point p = stroke.points.get(0);
                g.fill(new Ellipse2D.Double(p.x - 2, p.y - 2, 4, 4));
            }
        }
        for (Ball ball : balls) drawBall(g, ball);
        long now = debugMode ? debugStartedAt
                : screen == Screen.PAUSED ? pauseStartedAt : System.nanoTime();
        for (SinkingBall ball : sinkingBalls) drawSinkingBall(g, ball, now);
        if (debugMode && debugShowHitboxes) {
            g.setColor(new Color(220, 42, 42, 220));
            g.setStroke(new BasicStroke(1.4f));
            for (Ball ball : balls)
                g.draw(new Ellipse2D.Double(ball.x - BALL_RADIUS, ball.y - BALL_RADIUS,
                        BALL_RADIUS * 2, BALL_RADIUS * 2));
        }
        if (debugMode && !balls.isEmpty()) {
            debugSelectedBall = Math.max(0, Math.min(debugSelectedBall, balls.size() - 1));
            Ball selected = balls.get(debugSelectedBall);
            g.setColor(new Color(255, 177, 42));
            g.setStroke(new BasicStroke(2));
            g.draw(new Ellipse2D.Double(selected.x - 14, selected.y - 14, 28, 28));
        }
    }

    private void drawBall(Graphics2D g, Ball ball) {
        drawBall(g, ball.x, ball.y, ball.color);
    }

    private void drawBall(Graphics2D g, double x, double y, int color) {
        float r = (float) BALL_RADIUS;
        g.setColor(new Color(0, 0, 0, 100));
        g.fill(new Ellipse2D.Double(x - r + 2, y - r + 3, r * 2, r * 2));
        Point2D focus = new Point2D.Double(x - 3.5, y - 4);
        float[] fractions = {0f, 0.34f, 1f};
        Color[] shades = {Color.WHITE, PALETTE[color].brighter(), PALETTE[color].darker()};
        g.setPaint(new RadialGradientPaint(focus, r * 1.6f, fractions, shades));
        g.fill(new Ellipse2D.Double(x - r, y - r, r * 2, r * 2));
        g.setColor(new Color(255, 255, 255, 90));
        g.draw(new Ellipse2D.Double(x - r, y - r, r * 2, r * 2));
    }

    private void drawSinkingBall(Graphics2D g, SinkingBall ball, long now) {
        double progress = clamp((now - ball.startedAt) / (double) SINK_DURATION_NANOS, 0, 1);
        double spiralRadius = ball.startRadius * (1 - progress);
        double angle = ball.startAngle + progress * Math.PI * 4;
        double x = ball.holeX + Math.cos(angle) * spiralRadius;
        double y = ball.holeY + Math.sin(angle) * spiralRadius;
        double scale = 1 - progress * 0.82;

        Graphics2D sinking = (Graphics2D) g.create();
        sinking.translate(x, y);
        sinking.scale(scale, scale);
        drawBall(sinking, 0, 0, ball.color);
        sinking.dispose();
    }

    private void drawOverlay(Graphics2D g) {
        g.setColor(new Color(34, 48, 61, 135));
        g.fillRect(0, 0, getWidth(), getHeight());
        if (screen == Screen.START) {
            drawStartOverlay(g);
            return;
        }
        if (screen == Screen.PAUSED) {
            drawPauseOverlay(g);
            return;
        }
        int boxW = 460, boxH = 190;
        int boxX = (getWidth() - boxW) / 2, boxY = (getHeight() - boxH) / 2;
        g.setColor(new Color(239, 244, 249));
        g.fillRect(boxX, boxY, boxW, boxH);
        g.setColor(new Color(48, 82, 111));
        g.drawRect(boxX, boxY, boxW, boxH);
        g.setPaint(new GradientPaint(boxX, boxY, new Color(211, 229, 244),
                boxX, boxY + 38, new Color(155, 190, 218)));
        g.fillRect(boxX + 1, boxY + 1, boxW - 2, 38);
        String title, subtitle;
        if (screen == Screen.START) {
            title = "INKBALL";
            subtitle = "Guide every ball into a matching hole";
        } else if (screen == Screen.COMPLETE) {
            title = levelIndex + 1 == LEVEL_COUNT ? "ALL LEVELS COMPLETE!" : "LEVEL COMPLETE!";
            subtitle = "Score: " + score + "     Click or press Enter to continue";
        } else {
            title = "GAME OVER";
            subtitle = "Score: " + score + "     Click or press Enter to retry";
        }
        g.setFont(new Font("Tahoma", Font.BOLD, 21));
        g.setColor(new Color(28, 55, 78));
        drawCentered(g, title, getWidth() / 2, boxY + 72);
        g.setFont(new Font("Tahoma", Font.PLAIN, 14));
        g.setColor(new Color(45, 62, 77));
        drawCentered(g, subtitle, getWidth() / 2, boxY + 108);
        g.setFont(new Font("Tahoma", Font.PLAIN, 12));
        g.setColor(new Color(83, 101, 117));
        if (screen == Screen.START) {
            drawCentered(g, "by " + AUTHOR, getWidth() / 2, boxY + 130);
            drawCentered(g, "Click or press Enter to start   |   Draw with left mouse button",
                    getWidth() / 2, boxY + 155);
        } else {
            drawCentered(g, "Match each ball to a hole of the same color",
                    getWidth() / 2, boxY + 145);
        }
    }

    private void drawStartOverlay(Graphics2D g) {
        java.awt.Rectangle panel = startPanelBounds();
        drawMenuPanel(g, panel, "INKBALL", "Choose a difficulty, then start a new game");
        String[] names = {"EASY", "NORMAL", "HARD", "CUSTOM"};
        String[] descriptions = {"No timer", "2 min", "1 min", "Set options"};
        for (int i = 0; i < names.length; i++) {
            java.awt.Rectangle button = startDifficultyBounds(i);
            boolean selected = difficulty.ordinal() == i;
            drawMenuButton(g, button, selected);
            g.setFont(new Font("Tahoma", Font.BOLD, 12));
            g.setColor(selected ? Color.WHITE : new Color(34, 58, 78));
            drawCentered(g, names[i], button.x + button.width / 2, button.y + 19);
            g.setFont(new Font("Tahoma", Font.PLAIN, 10));
            g.setColor(selected ? Color.WHITE : new Color(65, 81, 96));
            drawCentered(g, descriptions[i], button.x + button.width / 2, button.y + 36);
        }

        String[] optionNames = {"BALL SPEED", "TIME LIMIT", "BALLS / COLOR", "INK SUPPLY"};
        String[] values = {
            String.format("%.2gx", CUSTOM_SPEEDS[customSpeedIndex]),
            CUSTOM_TIMES[customTimeIndex] == 0 ? "No timer" : formatTime(CUSTOM_TIMES[customTimeIndex]),
            Integer.toString(customBallCount),
            hasUnlimitedInk() ? "Unlimited" : CUSTOM_INK[customInkIndex] + " units"
        };
        for (int i = 0; i < optionNames.length; i++) {
            java.awt.Rectangle option = customOptionBounds(i);
            boolean enabled = difficulty == Difficulty.CUSTOM;
            g.setColor(enabled ? new Color(229, 238, 246) : new Color(218, 223, 228));
            g.fillRoundRect(option.x, option.y, option.width, option.height, 9, 9);
            g.setColor(enabled ? new Color(92, 123, 151) : new Color(160, 168, 175));
            g.drawRoundRect(option.x, option.y, option.width, option.height, 9, 9);
            g.setFont(new Font("Tahoma", Font.PLAIN, 10));
            g.setColor(enabled ? new Color(48, 68, 86) : new Color(119, 127, 134));
            drawCentered(g, optionNames[i], option.x + option.width / 2, option.y + 23);
            g.setFont(new Font("Tahoma", Font.BOLD, 13));
            drawCentered(g, values[i], option.x + option.width / 2, option.y + 48);
            g.setFont(new Font("Tahoma", Font.PLAIN, 9));
            drawCentered(g, "< click / right-click >", option.x + option.width / 2, option.y + 65);
        }

        java.awt.Rectangle start = startButtonBounds();
        drawMenuButton(g, start, true);
        g.setFont(new Font("Tahoma", Font.BOLD, 15));
        g.setColor(Color.WHITE);
        drawCentered(g, "START GAME", start.x + start.width / 2, start.y + 27);
        g.setFont(new Font("Tahoma", Font.PLAIN, 11));
        g.setColor(new Color(78, 96, 112));
        drawCentered(g, "InkBall 1.1 Release  |  by " + AUTHOR + "    |    Press 1-4 to select",
                getWidth() / 2, panel.y + 381);
    }

    private void drawPauseOverlay(Graphics2D g) {
        java.awt.Rectangle panel = pausePanelBounds();
        drawMenuPanel(g, panel, "PAUSED", "Press P or Escape to resume");
        String[] labels = {"RESUME", "RESTART", "MAIN MENU"};
        for (int i = 0; i < labels.length; i++) {
            java.awt.Rectangle button = pauseButtonBounds(i);
            drawMenuButton(g, button, i == 0);
            g.setFont(new Font("Tahoma", Font.BOLD, 12));
            g.setColor(i == 0 ? Color.WHITE : new Color(34, 58, 78));
            drawCentered(g, labels[i], button.x + button.width / 2, button.y + 26);
        }
    }

    private void drawMenuPanel(Graphics2D g, java.awt.Rectangle panel, String title, String subtitle) {
        g.setColor(new Color(239, 244, 249));
        g.fillRoundRect(panel.x, panel.y, panel.width, panel.height, 14, 14);
        g.setColor(new Color(48, 82, 111));
        g.drawRoundRect(panel.x, panel.y, panel.width, panel.height, 14, 14);
        g.setPaint(new GradientPaint(panel.x, panel.y, new Color(211, 229, 244),
                panel.x, panel.y + 48, new Color(155, 190, 218)));
        g.fillRoundRect(panel.x + 1, panel.y + 1, panel.width - 2, 48, 12, 12);
        g.setFont(new Font("Tahoma", Font.BOLD, 20));
        g.setColor(new Color(28, 55, 78));
        drawCentered(g, title, getWidth() / 2, panel.y + 31);
        g.setFont(new Font("Tahoma", Font.PLAIN, 12));
        g.setColor(new Color(45, 62, 77));
        drawCentered(g, subtitle, getWidth() / 2, panel.y + 71);
    }

    private void drawMenuButton(Graphics2D g, java.awt.Rectangle button, boolean selected) {
        g.setColor(selected ? new Color(46, 112, 165) : new Color(224, 233, 241));
        g.fillRoundRect(button.x, button.y, button.width, button.height, 9, 9);
        g.setColor(selected ? new Color(29, 76, 115) : new Color(119, 144, 164));
        g.drawRoundRect(button.x, button.y, button.width, button.height, 9, 9);
    }

    private static String formatTime(int seconds) {
        return String.format("%d:%02d", seconds / 60, seconds % 60);
    }

    private void drawCentered(Graphics2D g, String text, int centerX, int y) {
        FontMetrics metrics = g.getFontMetrics();
        g.drawString(text, centerX - metrics.stringWidth(text) / 2, y);
    }

    private static final class SoundFX {
        private final Clip[] clips = new Clip[4];
        private static final int SAMPLE_RATE = 44100;

        SoundFX() {
            double[] frequencies = {520, 210, 880, 120};
            int[] durations = {65, 55, 170, 220};
            for (int i = 0; i < clips.length; i++) {
                try {
                    byte[] data = tone(frequencies[i], durations[i]);
                    AudioFormat format = new AudioFormat(SAMPLE_RATE, 16, 1, true, false);
                    DataLine.Info info = new DataLine.Info(Clip.class, format);
                    clips[i] = (Clip) AudioSystem.getLine(info);
                    clips[i].open(format, data, 0, data.length);
                } catch (Exception ex) {
                    System.err.println("Sound effects unavailable: " + ex.getMessage());
                    close();
                    break;
                }
            }
        }

        void play(int index, boolean muted) {
            if (muted || index < 0 || index >= clips.length || clips[index] == null) return;
            Clip clip = clips[index];
            if (clip.isRunning()) return;
            clip.setFramePosition(0);
            clip.start();
        }

        private static byte[] tone(double frequency, int milliseconds) {
            int sampleCount = SAMPLE_RATE * milliseconds / 1000;
            byte[] data = new byte[sampleCount * 2];
            int attackSamples = SAMPLE_RATE / 125;
            int releaseSamples = SAMPLE_RATE * 12 / 1000;
            for (int i = 0; i < sampleCount; i++) {
                double attack = Math.min(1, i / (double) attackSamples);
                double release = Math.min(1, (sampleCount - 1 - i) / (double) releaseSamples);
                double envelope = Math.min(attack, release);
                short sample = (short) (Math.sin(2 * Math.PI * frequency * i / SAMPLE_RATE)
                        * 8000 * envelope);
                data[i * 2] = (byte) sample;
                data[i * 2 + 1] = (byte) (sample >>> 8);
            }
            return data;
        }

        private void close() {
            for (Clip clip : clips) if (clip != null) clip.close();
        }
    }

    public static void main(String[] args) {
        SwingUtilities.invokeLater(() -> {
            JFrame frame = new JFrame("InkBall");
            InkBall game = new InkBall();
            java.net.URL icon = InkBall.class.getResource("/InkBall.png");
            if (icon != null) frame.setIconImage(new javax.swing.ImageIcon(icon).getImage());
            java.awt.GraphicsDevice[] activeDisplay = {null};
            boolean[] fullscreen = {false};
            game.setFullscreenToggleAction(() -> {
                if (fullscreen[0]) {
                    java.awt.GraphicsDevice display = activeDisplay[0] == null
                            ? frame.getGraphicsConfiguration().getDevice() : activeDisplay[0];
                    if (display.getFullScreenWindow() == frame) display.setFullScreenWindow(null);
                    activeDisplay[0] = null;
                    frame.dispose();
                    frame.setUndecorated(false);
                    frame.setResizable(false);
                    game.setFullscreenMode(false, null);
                    frame.pack();
                    frame.setLocationRelativeTo(null);
                } else {
                    java.awt.GraphicsDevice display = frame.getGraphicsConfiguration().getDevice();
                    java.awt.PointerInfo pointer = java.awt.MouseInfo.getPointerInfo();
                    if (pointer != null) {
                        java.awt.Point pointerLocation = pointer.getLocation();
                        for (java.awt.GraphicsDevice candidate : GraphicsEnvironment
                                .getLocalGraphicsEnvironment().getScreenDevices()) {
                            if (candidate.getDefaultConfiguration().getBounds()
                                    .contains(pointerLocation)) {
                                display = candidate;
                                break;
                            }
                        }
                    }
                    Dimension screenSize;
                    if (display.isFullScreenSupported()) {
                        screenSize = display.getDefaultConfiguration().getBounds().getSize();
                    } else {
                        java.awt.Rectangle bounds = display.getDefaultConfiguration().getBounds();
                        screenSize = bounds.getSize();
                    }
                    frame.dispose();
                    frame.setUndecorated(true);
                    frame.setResizable(false);
                    game.setFullscreenMode(true, screenSize);
                    frame.setBounds(display.getDefaultConfiguration().getBounds());
                    activeDisplay[0] = display;
                    if (display.isFullScreenSupported()) display.setFullScreenWindow(frame);
                }
                fullscreen[0] = !fullscreen[0];
                frame.setVisible(true);
                game.requestFocusInWindow();
            });
            frame.setDefaultCloseOperation(JFrame.EXIT_ON_CLOSE);
            frame.setContentPane(game);
            frame.pack();
            frame.setResizable(false);
            frame.setLocationRelativeTo(null);
            frame.setVisible(true);
            game.requestFocusInWindow();
        });
    }
}
