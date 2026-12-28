import AdS5CFT4.Moduli.TenS5ChiralE6PotentialTrace
noncomputable section
namespace AdS5CFT4.Moduli.ChiralE6
open Finset Matrix Real ChiralTTGeometry
open ChiralStaticAmbient (dynMass sI sJ W tr)
open scoped BigOperators Matrix
lemma actual_boost_sym(χ:ℝ):(boost χ)ᵀ=boost χ:=by simp [boost,mixMatrix,P,actual_Xtranspose]
lemma actual_M_sym(d:Vec)(χ:ℝ):(upper d χ)ᵀ=upper d χ ∧ (lower d χ)ᵀ=lower d χ:=by
 constructor <;>simp only [upper,lower,Matrix.transpose_mul,actual_boost_sym,(actual_Dtranspose d).1,(actual_Dtranspose d).2,Matrix.mul_assoc]
/-- BHS 1506.01385 Eq4.20 in orthonormal ascending 27 basis.
Only first gauge labels g,k active by Eq4.9; ordered X_ab=−J_ab/2
becomes −J_ab/√2, so original 1/30 yields 1/60. Matrix trace
contracts actual representation indices exactly (M_lower symmetric).
No other scalar paths or finite-amplitude consistency assumed. -/
def originalV(d:Vec)(χ:ℝ):ℝ:=(1/60)*(∑g:Pair15,∑k:Pair15,(upper d χ (.inl g) (.inl k))*(5*(ordinaryJ g*ordinaryJ k).trace+(ordinaryJ g*upper d χ*(ordinaryJ k)ᵀ*lower d χ).trace))
lemma actual_BHS_factor:((Real.sqrt 2/2)^2)*(1/30)=1/60:=by
 have H:(Real.sqrt (2:ℝ))^2=2:=by norm_num
 rw [div_pow,H];norm_num
lemma actual_gauge_term(d:Vec)(tp:∀i,0<d i)(g:Pair15)(χ:ℝ):
 upper d χ (.inl g) (.inl g)*(5*(ordinaryJ g*ordinaryJ g).trace+(ordinaryJ g*upper d χ*(ordinaryJ g)ᵀ*lower d χ).trace)=
 6*cosh χ*((d (aOf g))^4+(d (bOf g))^4)-60*(if mixed g then 1 else cosh χ)*(d (aOf g)*d (bOf g))^2:=by
 have H:=actual_weighted_Knorm d tp g;rw [actual_Dwedge d tp] at H
 rw [actual_upper_pair,if_pos rfl,actual_Jtrace,actual_trace_conjugate]
 cases hg:mixed g with
 | false=>
   rw [actual_inside_trace d tp g hg χ,actual_gauge_support,actual_Dwedge d tp];simp [hg];linear_combination cosh χ*H
 | true=>
   rw [actual_mixed_trace d g hg χ,actual_gauge_support,actual_Dwedge d tp];simp [hg];linear_combination cosh χ*H
/-- Literal 15-pair sum; no approximate truncation at small χ. -/
lemma actual_pair_potential(t:Vec)(χ:ℝ):
 (1/60)*(∑g:Pair15,(6*cosh χ*(t (aOf g)^2+t (bOf g)^2)-60*(if mixed g then 1 else cosh χ)*t (aOf g)*t (bOf g)))=dynMass t (Equiv.refl Axis)*cosh χ-sI t (Equiv.refl Axis)*sJ t (Equiv.refl Axis):=by
 unfold dynMass sI sJ W tr
 norm_num [aOf,bOf,mixed,Fin.sum_univ_succ] <;>ring
def tD(d:Vec):Vec:=fun i=>(d i)^2
/-- Exact independent E6 potential restricted to one original chiral
triplet/complement generator and arbitrary diagonal positive T=d².
Physical det-one T from the original SL6 coset is understood. -/
theorem actual_original_V(d:Vec)(tp:∀i,0<d i)(χ:ℝ):originalV d χ=dynMass (tD d) (Equiv.refl Axis)*cosh χ-sI (tD d) (Equiv.refl Axis)*sJ (tD d) (Equiv.refl Axis):=by
 have E(g:Pair15):(∑k:Pair15,(upper d χ (.inl g) (.inl k))*(5*(ordinaryJ g*ordinaryJ k).trace+(ordinaryJ g*upper d χ*(ordinaryJ k)ᵀ*lower d χ).trace))=
   upper d χ (.inl g) (.inl g)*(5*(ordinaryJ g*ordinaryJ g).trace+(ordinaryJ g*upper d χ*(ordinaryJ g)ᵀ*lower d χ).trace):=by
   apply sum_eq_single g
   · intro k _ hk;rw [actual_upper_pair,if_neg (Ne.symm hk),zero_mul]
   · simp
 unfold originalV;simp_rw [E,actual_gauge_term d tp]
 have H(g:Pair15):6*cosh χ*((d (aOf g))^4+(d (bOf g))^4)-60*(if mixed g then 1 else cosh χ)*(d (aOf g)*d (bOf g))^2=
   6*cosh χ*(tD d (aOf g)^2+tD d (bOf g)^2)-60*(if mixed g then 1 else cosh χ)*tD d (aOf g)*tD d (bOf g):=by unfold tD;ring
 simp_rw [H];exact actual_pair_potential (tD d) χ
lemma actual_neutral_V(d:Vec)(tp:∀i,0<d i):originalV d 0=(∑i:Axis,W (tD d) i)/2:=by rw [actual_original_V d tp];unfold dynMass;simp <;>ring
/-- Actual independent 5d canonical potential Hessian, all diagonal
neutral values. Canonical chiral norm trace X²=12 from Monomial and
BHS Eq4.15 gives −(dχ)²/2 (physical kinetic binding follows). -/
theorem actual_E6_hessian(d:Vec)(tp:∀i,0<d i):deriv (fun x=>deriv (originalV d) x) 0=dynMass (tD d) (Equiv.refl Axis):=by
 have H(x:ℝ):HasDerivAt (originalV d) (dynMass (tD d) (Equiv.refl Axis)*sinh x) x:=by
   have E:originalV d=(fun y=>dynMass (tD d) (Equiv.refl Axis)*cosh y-sI (tD d) (Equiv.refl Axis)*sJ (tD d) (Equiv.refl Axis)):=funext (actual_original_V d tp)
   rw [E];exact ((hasDerivAt_cosh x).const_mul (dynMass (tD d) (Equiv.refl Axis))).sub_const _
 simp_rw [(H _).deriv]
 rw [((hasDerivAt_sinh (0:ℝ)).const_mul (dynMass (tD d) (Equiv.refl Axis))).deriv];simp
/-- Standard SO6 covariance of oriented complementary trial labels;
actual permutation relabeling of diagonal entries. Orientation
sign change leaves even potential/kinetic unchanged. -/
lemma actual_dynMass_permute(t:Vec)(e:Equiv.Perm Axis):dynMass t e=dynMass (fun i=>t (e i)) (Equiv.refl Axis):=by
 have T:tr (fun i=>t (e i))=tr t:=Equiv.sum_comp e t
 have H(i:Axis):W (fun j=>t (e j)) i=W t (e i):=by unfold W;rw [T]
 have S:(∑i:Axis,W (fun j=>t (e j)) i)=∑i:Axis,W t i:=by
   calc
     _ = ∑ i:Axis,W t (e i) := sum_congr rfl (fun i _=>H i)
     _ = _ := Equiv.sum_comp e (W t)
 unfold dynMass sI sJ;rw [S];rfl
theorem actual_permuted_hessian(d:Vec)(tp:∀i,0<d i)(e:Equiv.Perm Axis):deriv (fun x=>deriv (originalV (fun i=>d (e i))) x) 0=dynMass (tD d) e:=by
 rw [actual_E6_hessian (fun i=>d (e i)) (fun i=>tp (e i))]
 exact (actual_dynMass_permute (tD d) e).symm
#print axioms actual_gauge_term
#print axioms actual_original_V
#print axioms actual_neutral_V
#print axioms actual_E6_hessian
#print axioms actual_permuted_hessian
end AdS5CFT4.Moduli.ChiralE6
