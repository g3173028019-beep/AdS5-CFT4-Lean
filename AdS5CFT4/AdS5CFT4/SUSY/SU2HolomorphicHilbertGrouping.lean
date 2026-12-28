import AdS5CFT4.SUSY.SU2HolomorphicGramHilbert

/-! Group BOTH actual convergent Hilbert series by total
field number. The fiber of the exponent labels is
bijective to the exact finite label set of the physical
upper-bound theorem. The module family fibers are finite
by their genuine nonnegative weights. -/
noncomputable section
namespace AdS5CFT4.SUSY.SU2Holomorphic
open Real Finset Filter Set
open scoped BigOperators Topology

abbrev DegreeFiber{ι:Type*}(d:ι→ℕ)(n:ℕ):={p:ι // d p=n}

def gramIndexFiber(n:ℕ):GramBasisIndex n≃DegreeFiber gramPowerWeight n where
  toFun p:=⟨(fun i=>(p.val.1 i).val,p.val.2),p.property⟩
  invFun p:=⟨(fun i=>⟨p.val.1 i,by
    have J:p.val.1 i≤∑j:Fin 6,p.val.1 j:=single_le_sum (fun _ _=>Nat.zero_le _) (mem_univ i)
    have H:=p.property
    unfold gramPowerWeight basisWeight at H
    omega⟩,p.val.2),p.property⟩
  left_inv p:=by
    apply Subtype.ext
    apply Prod.ext
    · funext i
      apply Fin.ext
      rfl
    · rfl
  right_inv p:=rfl

def groupCount{ι:Type*}(d:ι→ℕ)(f:ι→ℝ)(n:ℕ):ℝ:=∑'p:DegreeFiber d n,f p.val

lemma group_count_series {ι:Type*}(d:ι→ℕ)(f:ι→ℝ)(N:∀p,0≤f p){u:ℝ}
    (H:HasSum f u):HasSum (groupCount d f) u:=by
  let E:((n:ℕ)×DegreeFiber d n)≃ι:=Equiv.sigmaFiberEquiv d
  have A:Summable (fun p:((n:ℕ)×DegreeFiber d n)=>f p.2.val):=E.summable_iff.mpr H.summable
  have B:=(summable_sigma_of_nonneg (fun p:((n:ℕ)×DegreeFiber d n)=>N p.2.val)).mp A
  have C:Summable (groupCount d f):=B.2
  convert C.hasSum using 1
  unfold groupCount
  rw [←A.tsum_sigma' B.1]
  exact ((E.tsum_eq f).trans H.tsum_eq).symm

def gramDim(n:ℕ):ℝ:=Fintype.card (GramBasisIndex n)

lemma group_gram_cell(t:ℝ)(n:ℕ):
    groupCount gramPowerWeight (gramPowerTerm t) n=gramDim n*t^n:=by
  unfold groupCount
  rw [←(gramIndexFiber n).tsum_eq]
  rw [tsum_fintype]
  have J(p:GramBasisIndex n):gramPowerTerm t ((gramIndexFiber n) p).val=t^n:=by
    unfold gramPowerTerm
    rw [((gramIndexFiber n) p).property]
  simp_rw [J]
  simp [gramDim,nsmul_eq_mul]

theorem gram_degree_hilbert{t:ℝ}(T:0<t)(H:t<1):
    HasSum (fun n=>gramDim n*t^n) ((1+t^3)/(1-t^2)^6):=by
  apply (group_count_series gramPowerWeight (gramPowerTerm t)
    (fun p=>pow_nonneg T.le _) (actual_gram_hilbert T H)).congr_fun
  intro n
  exact (group_gram_cell t n).symm

def moduleDegreeDim(n:ℕ):ℝ:=groupCount wordWeight moduleDim n

lemma group_module_cell(t:ℝ)(n:ℕ):
    groupCount wordWeight (countedModule t) n=moduleDegreeDim n*t^n:=by
  unfold moduleDegreeDim groupCount
  rw [←tsum_mul_right]
  apply tsum_congr
  intro p
  unfold countedModule
  rw [p.property]

theorem module_degree_hilbert{t:ℝ}(T:0<t)(H:t<1):
    HasSum (fun n=>moduleDegreeDim n*t^n) ((1+t^3)/(1-t^2)^6):=by
  apply (group_count_series wordWeight (countedModule t)
    (fun p=>by unfold countedModule moduleDim dimWt;positivity) (actual_module_hilbert T H)).congr_fun
  intro n
  exact (group_module_cell t n).symm

theorem actual_degree_saturation (D:ℕ→ℝ)(low:∀n,moduleDegreeDim n≤D n)(up:∀n,D n≤gramDim n):
    ∀n,moduleDegreeDim n=D n ∧ D n=gramDim n:=by
  let t:ℝ:=1/2
  have T:0<t:=by norm_num [t]
  have H:t<1:=by norm_num [t]
  have G:=gram_degree_hilbert T H
  have M:=module_degree_hilbert T H
  have S:HasSum (fun n=>gramDim n*t^n-moduleDegreeDim n*t^n) 0:=by
    convert G.sub M using 1 <;> simp
  have N(n:ℕ):0≤gramDim n*t^n-moduleDegreeDim n*t^n:=
    sub_nonneg.mpr (mul_le_mul_of_nonneg_right ((low n).trans (up n)) (pow_nonneg T.le _))
  intro n
  have V:=S.summable.le_tsum n (fun i _=>N i)
  rw [S.tsum_eq] at V
  have W:gramDim n*t^n≤moduleDegreeDim n*t^n:=by linarith
  have B:=le_of_mul_le_mul_right W (pow_pos T _)
  exact ⟨le_antisymm (low n) ((up n).trans B),le_antisymm (up n) (B.trans (low n))⟩

#print axioms group_count_series
#print axioms gram_degree_hilbert
#print axioms module_degree_hilbert
#print axioms actual_degree_saturation
end AdS5CFT4.SUSY.SU2Holomorphic
