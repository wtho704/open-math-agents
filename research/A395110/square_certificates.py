"""Render interval certificates as small, directly kernel-checkable Lean modules."""
from pathlib import Path
import json

DATA = Path(__file__).with_name("square-trees.json")


def sweep(box):
    """One simultaneous pass of the center and four neighboring constraints."""
    h, w = len(box), len(box[0])
    def inside(i, j):
        return 0 <= i < h and 0 <= j < w
    def get(i, j):
        return box[i][j] if inside(i, j) else (0, 0)
    def neighbors(i, j):
        return [(i-1, j), (i+1, j), (i, j-1), (i, j+1)]
    def step(i, j):
        adj = [get(x, y) for x, y in neighbors(i, j)]
        lo, hi = box[i][j]
        lo = max(lo, (sum(a for a, _ in adj)+3)//4)
        hi = min(hi, (sum(b for _, b in adj)+2)//4)
        for x, y in neighbors(i, j):
            if inside(x, y):
                others = [get(r, c) for r, c in neighbors(x, y) if (r, c) != (i, j)]
                lo = max(lo, 4*get(x, y)[0]-2-sum(b for _, b in others))
                hi = min(hi, 4*get(x, y)[1]-sum(a for a, _ in others))
        return lo, hi
    return [[step(i,j) for j in range(w)] for i in range(h)]


def write_stages(directory, h):
    w = h
    name = f"GridStages{h}x{w}"
    tree = json.loads(DATA.read_text())[str(h)]
    decls, boxes = [], {}
    def define_box(board):
        lines = [[(0, 0)]*(w+1)] + [[(0, 0)]+row for row in board]
        literal = "#["+",".join("#["+",".join(f"({a},{b})" for a,b in row)+"]" for row in lines)+"]"
        if literal not in boxes:
            label = f"b{len(boxes)}"
            boxes[literal] = label
            decls.append(f"def {label} : Box := {literal}")
        return boxes[literal]
    def ridge(s, i):
        return sum(min(i,s+1-i,k) for k in range(1,s//2+1))
    initial = [[(0,min(ridge(h,i+1),ridge(w,j+1))) for j in range(w)] for i in range(h)]
    source = define_box(initial)
    decls.append(f"theorem starting : initial {h} {w}={source} := by rfl")
    counter = 0
    def prove(board, tree):
        nonlocal counter
        n = counter
        counter += 1
        orig = define_box(board)
        steps = []
        for r in range(tree[1]):
            before = define_box(board)
            board = sweep(board)
            after = define_box(board)
            label = f"s{n}_{r}"
            steps.append(label)
            decls.append(f"theorem {label} : sweep {h} {w} {before}={after} := by rfl")
        end = define_box(board)
        if steps:
            steps_string = ",".join(steps)
            decls.append(f"theorem z{n} : iterate {h} {w} {orig} {tree[1]}={end} := by\n  simp only [iterate,{steps_string}]")
        else:
            decls.append(f"theorem z{n} : iterate {h} {w} {orig} 0={end} := rfl")
        if tree[0] == "cut":
            _, rounds, i, j, k, left, right = tree
            lo, hi = board[i-1][j-1]
            l = [row.copy() for row in board]
            r = [row.copy() for row in board]
            l[i-1][j-1], r[i-1][j-1] = (lo,k), (k+1,hi)
            lb, rb = define_box(l), define_box(r)
            lt, lc = prove(l, left)
            rt, rc = prove(r, right)
            decls.extend([
                f"theorem left{n} : cut {h} {w} {end} ({i},{j}) {k} true={lb} := by rfl",
                f"theorem right{n} : cut {h} {w} {end} ({i},{j}) {k} false={rb} := by rfl",
                f"def t{n} : Tree := .branch {rounds} {i} {j} {k} {lt} {rt}",
                f"theorem c{n} : check {h} {w} {orig} t{n}=true := by\n  simp only [t{n},check,z{n},left{n},right{n},{lc},{rc},Bool.and_self]"
            ])
        else:
            leaf = ("one " if tree[0]=="point" else "empty ")+" ".join(map(str, tree[1:]))
            decls.extend([
                f"def t{n} : Tree := .{leaf}",
                f"theorem c{n} : check {h} {w} {orig} t{n}=true := by\n  simp only [t{n},check,z{n}]\n  decide +kernel"
            ])
        return f"t{n}", f"c{n}"
    top, checked = prove(initial, tree)
    decls.append(f"theorem exact_count : Nat.card {{f : Field // rectvalid {h} {w} f}}={2**(h//2)} := by\n  apply count_of_check {h} {w} {top}\n  · rw [starting]; exact {checked}\n  · decide +kernel")
    previous, stages = "GridBoxes", []
    for start in range(0,len(decls),26):
        module = name+"Part"+str(start//26)
        text = [f"import {previous}",f"namespace {name}","open GridProfile GridBoxes",
                "set_option maxRecDepth 8192","set_option maxHeartbeats 0",
                *decls[start:start+26],f"end {name}"]
        if start+26 >= len(decls):
            text.append(f"#print axioms {name}.exact_count")
        (directory / (module+".lean")).write_text("\n".join(text)+"\n")
        stages.append(module)
        previous = module
    return stages
