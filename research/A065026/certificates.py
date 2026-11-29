"""Generate the sorted factor-class certificates. Each terminal comparison is proved in Lean."""
from pathlib import Path
import itertools


def write_certificates(folder, arity):
    seeds = [0,1,2,4,9,17,25,59,67,176,226,578,628,1340,1876,4472,5728]
    modules = []

    def name(tags):
        return ('sortedCert' if len(tags)<2 else 'cert') + str(arity) + '_' + '_'.join(map(str, tags))

    def statement(tags):
        product = 1
        variable = []
        for c in tags:
            if c <= 16:
                product *= seeds[c]
            else:
                variable.insert(0, c)
        code = tags[-1] if tags else 2
        g = f'({product},[' + ','.join(map(str, variable)) + '])'
        return f'sortedCheck 1 {arity-len(tags)} {code} {g}=true'

    def combine(tags):
        c = tags[-1] if tags else 2
        children = [tags+(i,) for i in range(c,19)]
        s = f'theorem {name(tags)} : {statement(tags)} := by\n'
        s += '  change ([' + ','.join(str(i) for i in range(c, 19)) + ']:List ℕ).all _=true\n'
        s += '  simp only [List.all_cons,List.all_nil,Bool.and_eq_true]\n'
        s += '  exact ⟨' + ','.join(name(h) for h in children) + ',True.intro⟩\n'
        return s

    # Split long proofs on fixed tags. Keeping at most two variable dimensions
    # per terminal decision here also keeps Lean's evaluator memory bounded.
    def visit(tags, lines):
        c = tags[-1] if tags else 2
        remaining = arity-len(tags)
        if remaining == 0 or (remaining <= 2 and all(a<=16 for a in tags) and c <= 16):
            lines.append(f'theorem {name(tags)} : {statement(tags)} := by decide +kernel\n')
        elif remaining == 1 and sum(a>16 for a in tags) <= 1:
            lines.append(f'theorem {name(tags)} : {statement(tags)} := by decide +kernel\n')
        else:
            for i in range(c,19):
                visit(tags+(i,),lines)
            lines.append(combine(tags))

    top = []
    for i in range(2,19):
        modules_i = []
        # Each module processes one or a few leading classes. Large classes
        # have more descendants and use separate kernel invocations.
        batches = [[j] for j in range(i,19)] if arity >= 5 and i <= 6 else [list(range(i,19))]
        for js in batches:
            lines=[]
            for j in js:
                visit((i,j),lines)
            m = f'BarkerA{arity}I{i:02d}J{js[0]:02d}'
            (folder/(m+'.lean')).write_text('import BarkerPartition\nnamespace Barker065026\n'
                'set_option maxHeartbeats 9000000\nset_option maxRecDepth 30000\n'
                +''.join(lines)+'end Barker065026\n')
            modules.append(m)
            modules_i.append(m)
        top.extend(modules_i)
    end=f'BarkerArity{arity}'
    lines=[*('import '+m+'\n' for m in top),'namespace Barker065026\nset_option maxRecDepth 30000\nset_option maxHeartbeats 9000000\n']
    for i in range(2,19):
        lines.append(combine((i,)))
    lines.append(combine(()))
    lines.append(f'theorem no_arity_{arity} (is : List ℕ) (len : is.length={arity}) (hi : ∀ i∈is,2 ≤ i)'
                 f' (n : ℕ) (hn : 17 ≤ n) : (is.map b).prod ≠ b n := sorted_exclusion {name(())} is len hi n hn\n')
    (folder/(end+'.lean')).write_text(''.join(lines)+'end Barker065026\n')
    return modules+[end]


if __name__=='__main__':
    import sys
    root=Path(__file__).parent
    for d in map(int,sys.argv[1:]):
        (root/f'arity{d}.modules').write_text('\n'.join(write_certificates(root,d))+'\n')
