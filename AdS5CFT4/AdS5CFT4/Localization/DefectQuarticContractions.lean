import AdS5CFT4.Localization.DefectQuarticSource
import AdS5CFT4.Localization.DefectQuarticNG
/-! # Original quartic contractions as actual source polynomials
Link the independently derived NG density −Y²trH/4+trH²/8−Tr(H²)/4
to the actual source polynomial whose four-distinct-source
coefficient is evaluated in DefectQuarticSource. This is a
genuine MvPolynomial product/linearity derivation, not assigning
the Wick combinatorial factor or selecting one tensor channel.
B and D are the actual symmetric polarization and gradient
contractions once the source legs are substituted.
-/
open Finset MvPolynomial Finsupp Filter Set
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.DefectQuarticContractions
open DefectQuarticSource
abbrev Pair:=I × I
abbrev Poly:=MvPolynomial I ℝ

def pairExp(p:Pair):I→₀ℕ:=single p.1 1+single p.2 1
def quad(f:Pair→ℝ):Poly:=∑p:Pair,monomial (pairExp p) (f p)
def cross(B D:Form):Poly:=∑p:Tuple,monomial (exponent p) (B p.1.1 p.1.2*B p.2.1 p.2.2*D p.1.1 p.2.1*D p.1.2 p.2.2)
def ySq(K:I→ℝ)(B:Form):Poly:=quad (fun p ↦B p.1 p.2*K p.1*K p.2)
def traceH(B D:Form):Poly:=quad (fun p ↦B p.1 p.2*D p.1 p.2)
def negativeNG(K:I→ℝ)(B D:Form):Poly:=
  C (1/4:ℝ)* (ySq K B*traceH B D)-C (1/8:ℝ)*(traceH B D*traceH B D)+C (1/4:ℝ)*cross B D

theorem exponents(p q:Pair):pairExp p+pairExp q=exponent (p,q):=by
  unfold pairExp exponent;abel

theorem actual_product(f g:Pair→ℝ):
    quad f*quad g=∑p:Tuple,monomial (exponent p) (f p.1*g p.2):=by
  unfold quad
  rw [show (∑p:Tuple,monomial (exponent p) (f p.1*g p.2))=
      ∑p:Pair,∑q:Pair,monomial (exponent (p,q)) (f p*g q) by rw [Fintype.sum_prod_type],
      Finset.sum_mul]
  simp_rw [Finset.mul_sum,MvPolynomial.monomial_mul,exponents]

theorem actual_vertex(K:I→ℝ)(B D:Form):negativeNG K B D=sourcePoly K B D:=by
  unfold negativeNG ySq traceH cross sourcePoly
  rw [actual_product,actual_product]
  simp_rw [Finset.mul_sum,MvPolynomial.C_mul_monomial]
  rw [←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
  apply sum_congr rfl
  intro p _
  rw [←map_sub,←map_add]
  congr 1
  unfold term
  ring

theorem actual_contact_coefficient(K:I→ℝ)(B D:Form)
    (HB:∀i j,B i j=B j i)(HD:∀i j,D i j=D j i):
    (negativeNG K B D).coeff target=
      channel K B D 0 1 2 3+channel K B D 0 2 1 3+channel K B D 0 3 1 2:=by
  rw [actual_vertex]
  exact three_pairings K B D HB HD

open DefectQuarticNG
open AdS5CFT4.Moduli.IIB.RR (FChart δdot)

theorem actual_worldsheet_limit {z:ℝ}(Z:0<z)(y:FChart)(v:Fin 2→FChart):
    Tendsto (fun s:ℝ ↦(z^2*Real.sqrt (actualMetric z s y v).det-1-s^2*(gram z v).trace/2)/s^4)
      (𝓝[≠] (0:ℝ))
      (𝓝 ((gram z v).trace^2/8-((gram z v)*(gram z v)).trace/4-δdot y y*(gram z v).trace/4)):=by
  have U:0≤δdot y y:=by unfold δdot;exact Finset.sum_nonneg (fun i _ ↦mul_self_nonneg (y i))
  have H:=physical_quartic U (gram z v).trace (gram z v).det
  rw [trace_det (gram z v)] at H
  apply H.congr'
  filter_upwards with s
  rw [actual_area Z]

#print axioms actual_worldsheet_limit
#print axioms actual_product
#print axioms actual_vertex
#print axioms actual_contact_coefficient
end AdS5CFT4.Localization.DefectQuarticContractions
