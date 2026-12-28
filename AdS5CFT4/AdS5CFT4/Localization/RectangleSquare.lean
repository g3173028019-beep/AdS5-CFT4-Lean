import AdS5CFT4.Localization.RectangleRankOrbit
import AdS5CFT4.Localization.OneBoxCollision
import AdS5CFT4.Localization.OneBoxMeasured
import AdS5CFT4.Localization.OneBoxWeakMatch
import Mathlib.Analysis.Calculus.Deriv.CompMul
/-! # Diagonal p×p residue: exact reduction to independent one-box integral
For a square the correction term in the actual rectangular residue
vanishes. Its remaining upper-pole color product is identical to the
one-box source after real Cartan rescaling by 1/p, with a genuine 1/p
normalization. This gives collision-free arbitrary-rank square source and
the full measured weak jet. The charge-four p=2 term uses the explicitly
evaluated Eq.3.47 of 1912.13365; general p×p remains conditional on the
published formula/conjectured orbit evaluation as appropriate. -/
noncomputable section
open Finset Complex MeasureTheory
namespace AdS5CFT4.Localization.RectangleRank
open InstantonRectangle

theorem edge_square_ratio(p:ℕ)(P:0<p)(d:ℝ)(D:d≠0):
    edge p p ((d:ℂ)+Complex.I)=OneBox.ratio 0 (d/(p:ℝ)):=by
  have A:(d:ℂ)≠0:=by exact_mod_cast D
  have B:(p:ℂ)≠0:=by exact_mod_cast P.ne'
  have C:(d:ℂ)+Complex.I*((p:ℂ)+p)≠0:=by
    intro H
    have E:=congrArg Complex.re H
    simp [Complex.mul_re] at E
    exact D E
  rw [edge_at_shift _ _ _ A C]
  unfold OneBox.ratio
  push_cast
  simp only [zero_pow (by decide:2≠0),sub_zero]
  have E:(d:ℂ)/(p:ℂ)+2*Complex.I≠0:=by
    have H:(d:ℂ)/(p:ℂ)+2*Complex.I=((d:ℂ)+Complex.I*((p:ℂ)+p))/(p:ℂ):=by
      field_simp [B]
      ring
    rw [H]
    exact div_ne_zero C B
  field_simp [A,B,C,E]
  ring_nf
  simp only [Complex.I_sq]
  have C':(d:ℂ)+(p:ℂ)*Complex.I*2≠0:=by convert C using 1;ring
  field_simp [C']
  ring

theorem square_edge_product{N:ℕ}(p:ℕ)(P:0<p)(a:Fin N→ℝ)(A:Function.Injective a)(i:Fin N):
    edgeProd p p a i (univ.erase i) Complex.I=
      star (OneBox.colourTerm (fun j↦a j/(p:ℝ)) i):=by
  unfold edgeProd OneBox.colourTerm
  rw [star_prod]
  apply prod_congr rfl
  intro j J
  have H:j≠i:=(mem_erase.mp J).1
  have E:a i-a j≠0:=sub_ne_zero.mpr (A.ne (Ne.symm H))
  rw [show shifted a i j Complex.I=((a i-a j:ℝ):ℂ)+Complex.I by unfold shifted;ring,
    edge_square_ratio p P _ E,←OneBox.ratio_zero_conj]
  congr 1
  ring

theorem square_hessian{N:ℕ}(p:ℕ)(P:0<p)(a:Fin N→ℝ)(A:Function.Injective a):
    (colourReadout p p a).re=OneBox.rawHessian (fun i↦a i/(p:ℝ))/(p:ℝ):=by
  rw [square_readout p P,Complex.re_sum]
  simp_rw [square_edge_product p P a A]
  have F(z:ℂ):((-(2:ℂ)/(p:ℂ))*star z).re=(-(2:ℝ)/(p:ℝ))*z.re:=by
    rw [div_mul_eq_mul_div]
    simp [Complex.div_re,Complex.mul_re,Complex.mul_im,Complex.normSq_apply,Complex.star_def]
    have C:(p:ℝ)≠0:=by exact_mod_cast P.ne'
    field_simp [C]
  simp_rw [F]
  rw [←mul_sum]
  unfold OneBox.rawHessian OneBox.colour
  rw [Complex.re_sum,div_eq_mul_inv]
  change _ = -2*(∑i:Fin N,(OneBox.colourTerm (fun j↦a j/(p:ℝ)) i).re)*(p:ℝ)⁻¹
  ring

theorem square_collision{N:ℕ}(p:ℕ)(P:0<p)(a:Fin N→ℝ)(A:Function.Injective a):
    (colourReadout p p a).re=OneBox.regularHessian (fun i↦a i/(p:ℝ))/(p:ℝ):=by
  rw [square_hessian p P a A]
  have B:Function.Injective (fun i:Fin N↦a i/(p:ℝ)):=by
    intro i j E
    have C:(p:ℝ)≠0:=by exact_mod_cast P.ne'
    exact A ((div_left_inj' C).mp E)
  unfold OneBox.rawHessian OneBox.regularHessian
  rw [OneBox.finite_colour_integral _ B]
  field_simp [Real.pi_ne_zero]

theorem regular_square_continuous{N:ℕ}(p:ℕ):
    Continuous (fun a:Fin N→ℝ↦OneBox.regularHessian (fun i↦a i/(p:ℝ))/(p:ℝ)):=by
  exact (OneBox.regular_continuous.comp (continuous_pi (fun i↦(continuous_apply i).div_const _))).div_const _

def measuredSquare(N p:ℕ)(s:ℝ):ℝ:=
  (∫a:cartan N,(colourReadout p p (OneBox.scaled s a)).re ∂weylMeasure N)/partition N

theorem square_measured{N p:ℕ}(P:0<p)(s:ℝ)(S:s≠0):
    measuredSquare N p s=OneBox.measuredOneBox N (s/(p:ℝ))/(p:ℝ):=by
  unfold measuredSquare OneBox.measuredOneBox
  have E:(∫a:cartan N,(colourReadout p p (OneBox.scaled s a)).re ∂weylMeasure N)=
    (∫a:cartan N,deriv (deriv (fun m:ℝ↦
      (EllipsoidInstantonSectors.coefficient (OneBox.scaled (s/(p:ℝ)) a) 1 1 (OneBox.shifted m) 1).re)) 0
      ∂weylMeasure N)/(p:ℝ):=by
    rw [←integral_div]
    apply integral_congr_ae
    filter_upwards [OneBox.weyl_regular (N:=N)] with a A
    rw [square_collision p P _ (OneBox.scaled_injective a s S A)]
    have F:(fun i:Fin N↦OneBox.scaled s a i/(p:ℝ))=OneBox.scaled (s/(p:ℝ)) a:=by
      funext i
      unfold OneBox.scaled
      ring
    rw [F,OneBox.true_hessian_integral _ (OneBox.scaled_injective a _ (div_ne_zero S (by exact_mod_cast P.ne')) A)]
  rw [E]
  ring

def weakSquare(N p:ℕ)(s:ℝ):ℝ:=OneBox.weakMass N ((p:ℝ)⁻¹*s)/(p:ℝ)

theorem weak_square_matches{N p:ℕ}(P:0<p)(s:ℝ)(S:s≠0):
    weakSquare N p s=measuredSquare N p s:=by
  rw [square_measured P s S,weakSquare,←OneBox.weakMass_matches _ _ (div_ne_zero S (by exact_mod_cast P.ne'))]
  congr 2
  ring

theorem square_weak_coeff(n p:ℕ)(P:0<p):
    (p:ℝ)^2*deriv (deriv (weakSquare (n+2) p)) 0/8=DGWRankPolynomial.B (n+2) 1/(p:ℝ):=by
  have D:deriv (weakSquare (n+2) p)=fun s:ℝ↦(p:ℝ)⁻¹*deriv (OneBox.weakMass (n+2)) ((p:ℝ)⁻¹*s)/(p:ℝ):=by
    funext s
    unfold weakSquare
    rw [deriv_div_const]
    exact congrArg (fun x:ℝ↦x/(p:ℝ)) (by
      simpa only [smul_eq_mul] using deriv_comp_mul_left ((p:ℝ)⁻¹) (OneBox.weakMass (n+2)) s)
  rw [D,deriv_div_const,deriv_const_mul_field,deriv_comp_mul_left]
  simp only [smul_eq_mul,mul_zero]
  have B:deriv (deriv (OneBox.weakMass (n+2))) 0=8*DGWRankPolynomial.B (n+2) 1:=by
    linarith [OneBox.oneBox_first_coeff n]
  rw [B]
  field_simp [show (p:ℝ)≠0 by exact_mod_cast P.ne'] <;>ring

#print axioms square_measured
#print axioms square_weak_coeff
end AdS5CFT4.Localization.RectangleRank
