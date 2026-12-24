# the files of one leg of four: every row file, the slow ones in pieces, dealt out in turn
import glob, os, sys
k = int(sys.argv[1]); P = {"evexfp": 4, "evexer": 6, "evexfk": 3, "evexmm": 3, "evexkm": 6, "evexsae": 3, "evexsd": 3, "evexrs": 6, "evexmd": 6, "fma": 4, "vexsilm": 2, "vexsile": 2, "cvt": 2, "vexfp": 2, "resfp": 2}
N = sorted(os.path.basename(f)[3:-8] for f in glob.glob("hwprobe/mk_*_rows.py"))
heavy = [n for n in N if n in P]; print(" ".join("%s:%d" % (n, P.get(n, 1)) for i, n in enumerate(heavy + [n for n in N if n not in P]) if i % 4 == k))
