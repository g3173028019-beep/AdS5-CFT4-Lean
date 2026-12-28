import AdS5CFT4.SUSY.SU2HolomorphicFlavorDimension

/-! Actual convergent count of all flavor modules of the
explicit highest-weight families. The determinant shifts
all three weights equally; summing this third independent
power gives exactly the six-Gram plus parity Hilbert upper
series. This identity is independent of any assumed
completeness of the families. -/
noncomputable section
namespace AdS5CFT4.SUSY.SU2Holomorphic
open Real Finset Filter
open scoped BigOperators Topology

abbrev Powers:=(ℕ×ℕ)×ℕ
def wordWeight(p:Powers):ℕ:=2*p.1.1+4*p.1.2+3*p.2
def moduleDim(p:Powers):ℝ:=dimWt p.1.1 p.1.2

def countedModule(t:ℝ)(p:Powers):ℝ:=moduleDim p*t^wordWeight p

lemma dim_rational {t:ℝ}(T:0<t)(H:t<1):
    (Bsum (t^2)*Asum (t^4)+Asum (t^2)*Bsum (t^4)+Asum (t^2)*Asum (t^4))*
      (1/(1-t^3))=(1+t^3)/(1-t^2)^6:=by
  have T2:1-t^2≠0:=by have J:=pow_lt_one₀ T.le H (by decide:2≠0);linarith
  have T3:1-t^3≠0:=by have J:=pow_lt_one₀ T.le H (by decide:3≠0);linarith
  have T4:1-t^4≠0:=by have J:=pow_lt_one₀ T.le H (by decide:4≠0);linarith
  unfold Asum Bsum
  field_simp
  ring

lemma counted_cell(t:ℝ)(p:Powers):
    countedModule t p=dimCell (t^2) (t^4) p.1.1 p.1.2*(t^3)^p.2:=by
  unfold countedModule moduleDim wordWeight dimCell
  simp only [←pow_mul,pow_add]
  ring

theorem actual_module_hilbert {t:ℝ}(T:0<t)(H:t<1):
    HasSum (countedModule t) ((1+t^3)/(1-t^2)^6):=by
  have T2:‖t^2‖<1:=by rw [Real.norm_of_nonneg (sq_nonneg _)];exact pow_lt_one₀ T.le H (by decide)
  have T3:‖t^3‖<1:=by rw [Real.norm_of_nonneg (pow_nonneg T.le _)];exact pow_lt_one₀ T.le H (by decide)
  have T4:‖t^4‖<1:=by rw [Real.norm_of_nonneg (pow_nonneg T.le _)];exact pow_lt_one₀ T.le H (by decide)
  have D:=actual_dim_double (sq_nonneg t) (pow_nonneg T.le 4) T2 T4
  have G:=hasSum_geometric_of_norm_lt_one T3
  have P(a:ℕ×ℕ):0≤dimCell (t^2) (t^4) a.1 a.2:=by unfold dimCell dimWt;positivity
  have S:Summable (fun p:Powers=>dimCell (t^2) (t^4) p.1.1 p.1.2*(t^3)^p.2):=by
    apply (summable_prod_of_nonneg (fun p=>mul_nonneg (P p.1) (pow_nonneg (pow_nonneg T.le _) _))).mpr
    refine ⟨fun a=>(G.mul_left (dimCell (t^2) (t^4) a.1 a.2)).summable,?_⟩
    have J(a:ℕ×ℕ):∑'n:ℕ,dimCell (t^2) (t^4) a.1 a.2*(t^3)^n=
        dimCell (t^2) (t^4) a.1 a.2*(1-t^3)⁻¹:=(G.mul_left _).tsum_eq
    simp_rw [J]
    exact D.summable.mul_right _
  have Q:=D.mul G S
  have V:HasSum (countedModule t) ((Bsum (t^2)*Asum (t^4)+Asum (t^2)*Bsum (t^4)+
      Asum (t^2)*Asum (t^4))*(1-t^3)⁻¹):=Q.congr_fun (counted_cell t)
  rw [←one_div,dim_rational T H] at V
  exact V

#print axioms dim_rational
#print axioms actual_module_hilbert
end AdS5CFT4.SUSY.SU2Holomorphic
