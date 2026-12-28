import AdS5CFT4.SUSY.RadialPrimaryTriangularInverse
import AdS5CFT4.SUSY.RadialSpectralFiberSum

/-! Actual reorganization of the whole positive descendant
cell sum by primary key and level. Summability is included
and proved before changing the order; no formal interchange
or finite truncation is used. -/
noncomputable section
namespace AdS5CFT4.SUSY.RadialPrimary
open Set Filter RadialSpectralInverse
open scoped Classical

def cellFromPrimary {ι:Type*}(K:ι→PrimaryKey)(f:ι→ℝ)(R:ℝ)(D:DescCoefficients)
    (j:ℕ)(p:ι×ℕ):ℝ:=f p.1*(R^p.2*D (K p.1) p.2 j)

def totalEnergy {ι:Type*}(K:ι→PrimaryKey)(p:ι×ℕ):ℝ:=(K p.1).1+(p.2:ℝ)

lemma group_indicator {ι:Type*}(E:ι→ℝ)(f:ι→ℝ)(e:ℝ):
    groupWeight E f e=∑'p,if E p=e then f p else 0:=by
  let s:Set ι:={p|E p=e}
  change (∑'p:s,f p.1)=_
  rw [tsum_subtype s f]
  apply tsum_congr
  intro p
  by_cases H:E p=e <;>simp [s,Set.indicator,H]

/-- Here the actual grouping key includes both energy and
primary spin, unlike the earlier scalar energy fiber. -/
abbrev KeyFiber {ι:Type*}(K:ι→PrimaryKey)(p:PrimaryKey):={i:ι // K i=p}

def keyEquiv {ι:Type*}(K:ι→PrimaryKey):(Σp:PrimaryKey,KeyFiber K p)≃ι where
  toFun p:=p.2.1
  invFun i:=⟨K i,⟨i,rfl⟩⟩
  left_inv p:=by rcases p with ⟨k,i,h⟩;subst k;rfl
  right_inv _:=rfl

def keyWeight {ι:Type*}(K:ι→PrimaryKey)(f:ι→ℝ)(p:PrimaryKey):ℝ:=
  ∑'i:KeyFiber K p,f i.1

theorem key_group_sum {ι:Type*}(K:ι→PrimaryKey)(f:ι→ℝ)(S:Summable f)(N:∀i,0≤f i):
    Summable (keyWeight K f) ∧ (∑'p,keyWeight K f p)=∑'i,f i:=by
  have A:Summable (fun p:(Σk:PrimaryKey,KeyFiber K k)=>f p.2.1):=
    (keyEquiv K).summable_iff.mpr S
  have B:=(summable_sigma_of_nonneg (fun p:(Σk:PrimaryKey,KeyFiber K k)=>N p.2.1)).mp A
  refine ⟨B.2,?_⟩
  unfold keyWeight
  rw [←A.tsum_sigma' B.1]
  exact (keyEquiv K).tsum_eq f

lemma key_group_weighted {ι:Type*}(K:ι→PrimaryKey)(f:ι→ℝ)(g:PrimaryKey→ℝ)(p:PrimaryKey):
    keyWeight K (fun i=>f i*g (K i)) p=keyWeight K f p*g p:=by
  unfold keyWeight
  rw [←tsum_mul_right]
  apply tsum_congr
  intro i
  change f i.1*g (K i.1)=f i.1*g p
  rw [i.2]

theorem actual_descendant_group {ι:Type*}(K:ι→PrimaryKey)(f:ι→ℝ)(R:ℝ)(D:DescCoefficients)
    (e:ℝ)(j:ℕ)(S:Summable (cellFromPrimary K f R D j))
    (N:∀p,0≤cellFromPrimary K f R D j p):
    Summable (fun n:ℕ=>descRow R D (keyWeight K f) e j n) ∧
    groupWeight (totalEnergy K) (cellFromPrimary K f R D j) e=
      spinTotal R D (keyWeight K f) e j:=by
  let g(p:ι×ℕ):ℝ:=if totalEnergy K p=e then cellFromPrimary K f R D j p else 0
  have gN(p:ι×ℕ):0≤g p:=by unfold g;split_ifs <;>first|exact N p|norm_num
  have gD(p:ι×ℕ):g p≤cellFromPrimary K f R D j p:=by unfold g;split_ifs <;>first|exact le_rfl|exact N p
  have gS:=Summable.of_nonneg_of_le gN gD S
  have Swap:Summable (fun p:ℕ×ι=>g (p.2,p.1)):=gS.prod_symm
  have T:=(summable_prod_of_nonneg (f:=fun p:ℕ×ι=>g (p.2,p.1)) (fun p=>gN _)).mp Swap
  have A(n:ℕ):∑'i,g (i,n)=descRow R D (keyWeight K f) e j n:=by
    have F: (fun i=>g (i,n))=fun i=>f i*descFactor R D e j n (K i):=by
      funext i
      unfold g descFactor cellFromPrimary totalEnergy
      by_cases H:(K i).1+(n:ℝ)=e <;>simp [H]
    have J:Summable (fun i=>f i*descFactor R D e j n (K i)):=by rw [←F];exact T.1 n
    have M(i:ι):0≤f i*descFactor R D e j n (K i):=by rw [←congrFun F i];exact gN _
    rw [F,←(key_group_sum K _ J M).2]
    unfold descRow
    apply tsum_congr
    intro p
    exact key_group_weighted K f (descFactor R D e j n) p
  refine ⟨T.2.congr (fun n=>A n),?_⟩
  rw [group_indicator]
  change (∑'p,g p)=_
  rw [←(Equiv.prodComm ℕ ι).tsum_eq g]
  change (∑'p:ℕ×ι,g (p.2,p.1))=_
  rw [Swap.tsum_prod' T.1]
  unfold spinTotal
  simp_rw [A]

#print axioms actual_descendant_group
end AdS5CFT4.SUSY.RadialPrimary
