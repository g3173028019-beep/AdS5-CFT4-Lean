import AdS5CFT4.Localization.OrientifoldCartanDegree
import AdS4CFT3.D4FluxHalfBPSFiniteRankTrace
/-! # True convergent finite-rank Hilbert charge trace
The index set is the actual independent graded basis just
obtained from invariant polynomials. The B/C labels are the
exponent vectors; D has two disjoint parity sectors. This is
a protected Cartan algebra trace, not a claim about ordinary
thermal entropy or the full 1/16-BPS index.
-/
noncomputable section
open Real Finset
namespace AdS5CFT4.Localization.OrientifoldCartan

open AdS4CFT3.D4FluxHalfBPSFermiSea (GNO boxes)
open AdS4CFT3.D4FluxHalfBPSFiniteRankTrace (strip product fugacity)
-- Only the generic partition geometric-series theorem is reused.
-- There is no ABJM physical occupation or measure in this label equivalence.
def partitionLabels:∀n:ℕ,(Fin n→ℕ)≃GNO n
  | 0 => {
    toFun:=fun _↦⟨Fin.elim0,fun i↦Fin.elim0 i⟩
    invFun:=fun _↦Fin.elim0
    left_inv:=fun f↦funext fun i↦Fin.elim0 i
    right_inv:=fun f↦Subtype.ext (funext fun i↦Fin.elim0 i)}
  | n+1 => (Fin.snocEquiv (fun _:Fin (n+1)↦ℕ)).symm.trans
      ((Equiv.prodCongr (Equiv.refl ℕ) (partitionLabels n)).trans (strip n))
theorem partition_degree(n:ℕ)(f:Fin n→ℕ):
    boxes (partitionLabels n f)=∑i:Fin n,(i.val+1)*f i:=by
  induction n with
  | zero=>simp [boxes]
  | succ n ih=>
    change boxes (AdS4CFT3.D4FluxHalfBPSFiniteRankTrace.insert (f (Fin.last n))
      (partitionLabels n (fun i↦f i.castSucc)))=_
    rw [AdS4CFT3.D4FluxHalfBPSFiniteRankTrace.rectangle,ih,Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last]
    omega
def hilbertProduct(n:ℕ)(q:ℝ):ℝ:=∏i:Fin n,(1-q^(2*(i.val+1)))⁻¹
theorem BC_trace(n:ℕ)(q:ℝ)(Q:0≤q)(R:q<1):
    HasSum (fun d:Exp n↦q^weight d) (hilbertProduct n q):=by
  let E:Exp n≃GNO n:=Finsupp.equivFunOnFinite.trans (partitionLabels n)
  have H:=AdS4CFT3.D4FluxHalfBPSFiniteRankTrace.sum 2 (by decide) q Q R n
  rw [←E.hasSum_iff] at H
  have J:(fugacity 2 q ∘ E)=(fun d:Exp n↦q^weight d):=by
    funext d
    unfold fugacity AdS4CFT3.D4FluxHalfBPSFermiSea.RCharge weight
    dsimp [E]
    rw [partition_degree,Finset.mul_sum]
    simp_rw [Nat.mul_assoc]
    rfl
  rw [J] at H
  have K:hilbertProduct n q=product 2 q n:=
    Fin.prod_univ_eq_prod_range (fun i:ℕ↦(1-q^(2*(i+1)))⁻¹) n
  rw [K]
  exact H

def branchLabels(n:ℕ):(Exp n⊕Exp n)≃Fin 2×Exp n where
  toFun x:=x.elim (fun d↦(0,d)) (fun d↦(1,d))
  invFun x:=if x.1=0 then Sum.inl x.2 else Sum.inr x.2
  left_inv x:=by cases x <;>simp
  right_inv x:=by
    rcases x with ⟨b,d⟩
    fin_cases b <;>simp
theorem D_trace(n:ℕ)(q:ℝ)(Q:0≤q)(R:q<1):
    HasSum (fun x:Fin 2×Exp n↦q^(weight x.2+x.1.val*n)) ((1+q^n)*hilbertProduct n q):=by
  let f:Fin 2×Exp n→ℝ:=fun x↦q^(weight x.2+x.1.val*n)
  have H:=BC_trace n q Q R
  have M:HasSum (f ∘ branchLabels n ∘ Sum.inl) (hilbertProduct n q):=by
    simpa [f,branchLabels,Function.comp_def] using H
  have J:HasSum (f ∘ branchLabels n ∘ Sum.inr) (q^n*hilbertProduct n q):=by
    simpa [f,branchLabels,Function.comp_def,pow_add,mul_comm] using H.mul_left (q^n)
  have Z:HasSum (f ∘ branchLabels n) (hilbertProduct n q+q^n*hilbertProduct n q):=M.sum J
  rw [(branchLabels n).hasSum_iff] at Z
  convert Z using 1
  ring
theorem D_product(n:ℕ)(q:ℝ)(Q:0≤q)(R:q<1):
    (∑' x:Fin 2×Exp (n+1),q^(weight x.2+x.1.val*(n+1)))=
      hilbertProduct n q*(1-q^(n+1))⁻¹:=by
  have P:hilbertProduct (n+1) q=hilbertProduct n q*(1-q^(2*(n+1)))⁻¹:=by
    unfold hilbertProduct
    rw [Fin.prod_univ_castSucc]
    rfl
  rw [(D_trace (n+1) q Q R).tsum_eq,P]
  let x:=q^(n+1)
  have A:0≤x:=pow_nonneg Q _
  have B:x<1:=pow_lt_one₀ Q R (by omega)
  have S:1+x≠0:=by positivity
  have T:1-x≠0:=ne_of_gt (sub_pos.mpr B)
  have V:1-x^2≠0:=ne_of_gt (sub_pos.mpr (by nlinarith [mul_pos (sub_pos.mpr B) (show 0<1+x by positivity)]))
  have F:(1+x)*(1-x^2)⁻¹=(1-x)⁻¹:=by
    field_simp [T,V]
    ring
  rw [show 2*(n+1)=(n+1)*2 by ring,pow_mul]
  change (1+x)*(hilbertProduct n q*(1-x^2)⁻¹)=hilbertProduct n q*(1-x)⁻¹
  calc
    _=hilbertProduct n q*((1+x)*(1-x^2)⁻¹):=by ring
    _=_:=by rw [F]
#print axioms partition_degree
#print axioms BC_trace
#print axioms D_trace
#print axioms D_product
end AdS5CFT4.Localization.OrientifoldCartan
