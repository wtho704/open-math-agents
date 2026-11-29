"""Render the 1,663 local upper bounds for side nine and the side-ten witness."""
from pathlib import Path
import json


def write_corner_stages(d):
    n=9
    high={}; events={}; origin={}; labels={}
    for i in range(n+2):
     for j in range(n+2):
      p=i,j
      h=2*i*(n+1-i) if 1<=i<=n and 1<=j<=n else 0
      high[p]=h;ev=(i,j,h);events[ev]=None;origin[p]=ev
    while high[1,1]>2:
     changes={}
     for i in range(1,n+1):
      for j in range(1,n+1):
       neighbors=[(i-1,j),(i+1,j),(i,j-1),(i,j+1)]
       bound=(3+sum(high[p] for p in neighbors))//4
       if bound<high[i,j]:changes[i,j]=bound,[origin[p] for p in neighbors]
     assert changes
     for (i,j),(b,children) in changes.items():
      ev=i,j,b;events[ev]=children;origin[i,j]=ev;high[i,j]=b
    decls=[]
    def need(ev):
     if ev in labels:return labels[ev]
     i,j,b=ev;kids=events[ev]
     if kids is None:
      proof=f'initial_bound s {i} {j} {b} (by decide +kernel)'
     else:
      names=[need(e) for e in kids]
      proof=f'local_bound s {i} {j} {b} (by decide +kernel)'+''.join(f' ({e} s)' for e in names)+' (by decide +kernel)'
     name=f'e{len(labels)}';labels[ev]=name
     decls.append(f'theorem {name} {{f : Field}} (s : Sub 9 9 f) : f ({i},{j}) ≤ {b} :=\n  {proof}')
     return name
    root=need(origin[1,1])
    grid=json.loads(Path(__file__).with_name('corner-ten.json').read_text())
    table='#['+','.join('#['+','.join(map(str,row))+']' for row in grid)+']'
    suffix=f'''
theorem corner_nine {{f : Field}} (s : Sub 9 9 f) : f (1,1) ≤ 2 := {root} s

def dataTen : Array (Array ℤ) := {table}
theorem ten_valid : rectK 10 10 3 (fromTable 10 dataTen) := table_valid 10 dataTen (by decide +kernel)

theorem first_three (n : ℕ) :
    (∃ f : Field, rectK n n 3 f ∧ 3 ≤ f (1,1)) ↔ 10 ≤ n := by
  constructor
  · rintro ⟨f,v,tall⟩
    by_contra! small
    have up := corner_nine (larger_sub (by omega) v); omega
  · intro large
    obtain ⟨f,valid,up⟩ := greatest_field n n
    have t := up _ (larger_sub large ten_valid) (1,1)
    have anchor : fromTable 10 dataTen (1,1)=3 := by rfl
    rw [anchor] at t; exact ⟨f,valid,t⟩
'''
    prev='GridCornerChecks';stages=[]
    for i in range(0,len(decls),130):
     name='GridCornerTenPart'+str(i//130);end=i+130>=len(decls)
     src=[f'import {prev}','namespace GridCornerTen','open GridCorner GridProfile OMA.S_oeis_a395110','set_option maxHeartbeats 0',*decls[i:i+130]]
     if end:src.append(suffix)
     src.append('end GridCornerTen')
     if end:src.append('#print axioms GridCornerTen.first_three')
     (d/(name+'.lean')).write_text('\n'.join(src)+'\n');prev=name;stages.append(name)
    return stages
