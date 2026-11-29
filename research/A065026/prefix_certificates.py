"""Generate finite exact arithmetic certificates for the original, unrestricted greedy rule."""
from pathlib import Path


def write_prefix(folder, N=1024):
    arr=[0,1,2,4,9,17,25,59,67,176,226,578,628,1340,1876,4472,5728,13952]
    for i in range(18,N+1):
        arr.append(2*arr[i-2]+4*arr[i-4]-2*arr[i-6])
    common='\nnamespace Barker065026\nset_option maxRecDepth 30000\nset_option maxHeartbeats 6000000\n'
    bank='import BarkerDivisors\n'+common
    chunk=32
    blocks=[a for a in range(0,len(arr),chunk)]
    for a in blocks:
        bank+=f'def prefixChunk{a} : Array ℕ := #['+','.join(map(str,arr[a:a+chunk]))+']\n'
    bank+='def prefixTable : Array (Array ℕ) := #['+','.join(f'prefixChunk{a}' for a in blocks)+']\n'
    bank+='def tableValue (n : ℕ) := ((prefixTable[n/32]?).getD #[])[n%32]?.getD 0\n'
    bank+='theorem table_initial (i : ℕ) (h : i ≤ 22) : tableValue i=b i := (by decide +kernel : ∀ j : Fin 23, tableValue j.val=b j.val) ⟨i,by omega⟩\n'
    phases=list(range(23,N+1,32))
    for a in phases:
        width=min(32,N+1-a)
        bank+=f'theorem recur{a} (i : Fin {width}) : stepTest tableValue ({a}+i.val)=true := (by decide +kernel : ∀ j : Fin {width},stepTest tableValue ({a}+j.val)=true) i\n'
    bank+=f'theorem table_matches (i : ℕ) (hi : i ≤ {N}) : tableValue i=b i := by\n'
    bank+=f'  apply table_induction tableValue {N} table_initial _ i hi\n  intro n lo hn\n'
    for a in phases[:-1]:
        bank+=f'  by_cases h{a} : n<{a+32}\n  · simpa only [show {a}+(n-{a})=n by omega] using recur{a} ⟨n-{a},by omega⟩\n'
    a=phases[-1]
    bank+=f'  simpa only [show {a}+(n-{a})=n by omega] using recur{a} ⟨n-{a},by omega⟩\nend Barker065026\n'
    (folder/'BarkerPrefixTable.lean').write_text(bank)
    mods=['BarkerPrefixTable']
    starts=list(range(17,N+1,32))
    for first in starts:
        number=min(32,N-first+1)
        mod=f'BarkerPrefix{first:05d}'
        body=f'import BarkerPrefixTable\n{common}'
        # One decision per four terms limits the peak live expression size.
        shards=list(range(first,first+number,4))
        for low in shards:
            width=min(4,first+number-low)
            body+=f'theorem dv{low} (j : Fin {width}) : divisorProduct tableValue ({low}+j.val)<tableValue ({low}+j.val) := (by decide +kernel : ∀ k : Fin {width}, divisorProduct tableValue ({low}+k.val)<tableValue ({low}+k.val)) j\n'
        body+=f'theorem window{first} (n : ℕ) (lo : {first} ≤ n) (hi : n<{first+number}) : divisorProduct tableValue n<tableValue n := by\n'
        for low in shards[:-1]:
            body+=f'  by_cases h{low} : n<{low+4}\n  · simpa only [show {low}+(n-{low})=n by omega] using dv{low} ⟨n-{low},by omega⟩\n'
        low=shards[-1]
        body+=f'  simpa only [show {low}+(n-{low})=n by omega] using dv{low} ⟨n-{low},by omega⟩\nend Barker065026\n'
        (folder/(mod+'.lean')).write_text(body);mods.append(mod)
    text=''.join('import '+m+'\n' for m in mods[1:])+common
    text+=f'theorem unrestricted_prefix (n : ℕ) (hn : n ≤ {N}) : OMA.S_oeis_a065026.a n=b n := by\n'
    text+=f'  apply agree_if_no_product {N} _ n hn\n  intro j lo hi\n  apply divisor_product_excludes\n'
    text+='  rw [← divisor_congr tableValue j (fun k hk => table_matches k (hk.trans hi)),← table_matches j hi]\n'
    # A balanced search in the block endpoints gives a small typed proof term.
    def combine(items,indent):
        if len(items)==1:
            return indent+f'exact window{items[0]} j (by omega) (by omega)\n'
        mid=len(items)//2;cut=items[mid]
        return (indent+f'by_cases v{cut} : j<{cut}\n'+indent+'· '+combine(items[:mid],indent+'  ').lstrip()
            +indent+'· '+combine(items[mid:],indent+'  ').lstrip())
    text+=combine(starts,'  ')
    text+=f'theorem unrestricted_recurrence_through_{N} (n : ℕ) (lo : 17<n) (hi : n ≤ {N}) :\n'
    text+='    let a := OMA.S_oeis_a065026.a\n    (a n:ℤ)=2*(a (n-2):ℤ)+4*(a (n-4):ℤ)-2*(a (n-6):ℤ) := by\n'
    text+='  dsimp only; rw [unrestricted_prefix n hi,unrestricted_prefix _ (by omega),unrestricted_prefix _ (by omega),unrestricted_prefix _ (by omega)]\n  exact predicted_recurrence n lo\nend Barker065026\n'
    (folder/'BarkerUnrestricted.lean').write_text(text)
    return mods+['BarkerUnrestricted']


if __name__ == '__main__':
    import sys
    d=Path(__file__).parent
    (d/'prefix.modules').write_text('\n'.join(write_prefix(d,int(sys.argv[1]) if len(sys.argv)>1 else 1024))+'\n')
