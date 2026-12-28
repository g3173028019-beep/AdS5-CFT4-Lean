import AdS5CFT4.Localization.CurvatureNotebookAllgMoments
import AdS5CFT4.Localization.CurvatureNotebookBinding
import AdS5CFT4.Localization.CurvatureContourContinuity
/-! The actual constant part of each of the three original
ancillary-source kernels cancels independently, for all real
g>0 and |φ|<π. The proof uses the source's nine rational
structures and exact sinh Laurent identity, not a subtraction
chosen to match the weak expansion. -/
noncomputable section
open Complex Real Set MeasureTheory
namespace AdS5CFT4.Localization.CurvatureNotebookBessel
open AdS5CFT4.Localization.CurvatureContour
  (z zinv w jac int_char circle_int circle2 circle2_support w_cont jac_cont z_cont)
open AdS5CFT4.Localization.SchurGas (circle)
open AdS5CFT4.Localization.CuspLaurent (char)
open AdS5CFT4.Localization.CurvatureNotebook (reducedA reducedB reducedR)

def srcA(g φ t:ℝ):ℂ:=w t*jac t*eMinus g φ t
def srcB(g φ t:ℝ):ℂ:=w t*eMinus g φ t
def srcC(g φ t:ℝ):ℂ:=w t*jac t*rAll g φ t*ePlus g φ t
def srcD(g φ t:ℝ):ℂ:=w t*rAll g φ t*ePlus g φ t
def srcE(g φ t:ℝ):ℂ:=w t*jac t*(rAll g φ t)^2*ePlus g φ t
def srcF(g φ t:ℝ):ℂ:=w t*(rAll g φ t)^2*ePlus g φ t
def srcX(g φ t:ℝ):ℂ:=w t*jac t*rAll g φ t
def srcY(g φ t:ℝ):ℂ:=w t*rAll g φ t

-- Separable source decomposition in the original (unabsorbed)
-- exponential convention. Every function is continuous for
-- the actual nonzero Bessel normalization.
def plusSeparated(g φ:ℝ)(p:ℝ×ℝ):ℂ:=
    -2*(srcA g φ p.1*srcE g φ p.2)+ -2*(srcC g φ p.1*srcC g φ p.2)
    +2*(srcA g φ p.1*srcD g φ p.2)+2*(srcB g φ p.1*srcC g φ p.2)
    +rhoAll g φ*(srcB g φ p.1*srcE g φ p.2)
def minusSeparated(g φ:ℝ)(p:ℝ×ℝ):ℂ:=
    rhoAll g φ*(srcF g φ p.1*srcA g φ p.2)
def zeroSeparated(g φ:ℝ)(p:ℝ×ℝ):ℂ:=
    2*(srcX g φ p.1*srcX g φ p.2)-4*(z p.1*srcX g φ p.2)
    -2*rhoAll g φ*(srcY g φ p.1*srcX g φ p.2)

lemma eMinus_cont(g φ:ℝ):Continuous (eMinus g φ):=by unfold eMinus;fun_prop
lemma ePlus_cont(g φ:ℝ):Continuous (ePlus g φ):=by unfold ePlus;fun_prop
lemma cont_A(g φ:ℝ):Continuous (srcA g φ):=(w_cont.mul jac_cont).mul (eMinus_cont _ _)
lemma cont_B(g φ:ℝ):Continuous (srcB g φ):=w_cont.mul (eMinus_cont _ _)
lemma cont_C {g φ:ℝ}(G:0<g)(H:|φ|<π):Continuous (srcC g φ):=
  ((w_cont.mul jac_cont).mul (rAll_cont G H)).mul (ePlus_cont _ _)
lemma cont_D {g φ:ℝ}(G:0<g)(H:|φ|<π):Continuous (srcD g φ):=
  (w_cont.mul (rAll_cont G H)).mul (ePlus_cont _ _)
lemma cont_E {g φ:ℝ}(G:0<g)(H:|φ|<π):Continuous (srcE g φ):=
  ((w_cont.mul jac_cont).mul ((rAll_cont G H).pow 2)).mul (ePlus_cont _ _)
lemma cont_F {g φ:ℝ}(G:0<g)(H:|φ|<π):Continuous (srcF g φ):=
  (w_cont.mul ((rAll_cont G H).pow 2)).mul (ePlus_cont _ _)
lemma cont_X {g φ:ℝ}(G:0<g)(H:|φ|<π):Continuous (srcX g φ):=
  (w_cont.mul jac_cont).mul (rAll_cont G H)
lemma cont_Y {g φ:ℝ}(G:0<g)(H:|φ|<π):Continuous (srcY g φ):=
  w_cont.mul (rAll_cont G H)

lemma product_int {f h:ℝ→ℂ}(srcF:Continuous f)(H:Continuous h):
    Integrable (fun p:ℝ×ℝ=>f p.1*h p.2) circle2:=
  (circle_int f srcF).smul_prod (circle_int h H)

lemma product_integral (f h:ℝ→ℂ):
    (∫p,f p.1*h p.2 ∂circle2)=(∫t,f t ∂circle)*(∫t,h t ∂circle):=
  integral_prod_mul _ _

theorem actual_plus_mass_zero(g φ:ℝ)(G:0<g)(H:|φ|<π):
    (∫p,plusSeparated g φ p ∂circle2)=0:=by
  have I1:Integrable (fun p:ℝ×ℝ=>-2*(srcA g φ p.1*srcE g φ p.2)) circle2:=
    (product_int (cont_A _ _) (cont_E G H)).const_mul _
  have I2:Integrable (fun p:ℝ×ℝ=>-2*(srcC g φ p.1*srcC g φ p.2)) circle2:=
    (product_int (cont_C G H) (cont_C G H)).const_mul _
  have I3:Integrable (fun p:ℝ×ℝ=>2*(srcA g φ p.1*srcD g φ p.2)) circle2:=
    (product_int (cont_A _ _) (cont_D G H)).const_mul _
  have I4:Integrable (fun p:ℝ×ℝ=>2*(srcB g φ p.1*srcC g φ p.2)) circle2:=
    (product_int (cont_B _ _) (cont_C G H)).const_mul _
  have I5:Integrable (fun p:ℝ×ℝ=>rhoAll g φ*(srcB g φ p.1*srcE g φ p.2)) circle2:=
    (product_int (cont_B _ _) (cont_E G H)).const_mul _
  unfold plusSeparated
  have Q12:Integrable (fun p:ℝ×ℝ=>-2*(srcA g φ p.1*srcE g φ p.2)+ -2*(srcC g φ p.1*srcC g φ p.2)) circle2:=I1.add I2
  have Q123:Integrable (fun p:ℝ×ℝ=>-2*(srcA g φ p.1*srcE g φ p.2)+ -2*(srcC g φ p.1*srcC g φ p.2)
    +2*(srcA g φ p.1*srcD g φ p.2)) circle2:=Q12.add I3
  have Q1234:Integrable (fun p:ℝ×ℝ=>-2*(srcA g φ p.1*srcE g φ p.2)+ -2*(srcC g φ p.1*srcC g φ p.2)
    +2*(srcA g φ p.1*srcD g φ p.2)+2*(srcB g φ p.1*srcC g φ p.2)) circle2:=Q123.add I4
  rw [integral_add Q1234 I5,integral_add Q123 I4,integral_add Q12 I3,integral_add I1 I2]
  simp_rw [integral_const_mul,product_integral]
  unfold srcA srcB srcC
  rw [odd_j_eMinus,odd_eMinus,actual_odd_r g φ G H]
  ring

theorem actual_minus_mass_zero(g φ:ℝ):
    (∫p,minusSeparated g φ p ∂circle2)=0:=by
  unfold minusSeparated
  rw [integral_const_mul,product_integral]
  unfold srcA
  rw [odd_j_eMinus,mul_zero,mul_zero]

theorem actual_zero_mass_zero(g φ:ℝ)(G:0<g)(H:|φ|<π):
    (∫p,zeroSeparated g φ p ∂circle2)=0:=by
  have I1:Integrable (fun p:ℝ×ℝ=>2*(srcX g φ p.1*srcX g φ p.2)) circle2:=
    (product_int (cont_X G H) (cont_X G H)).const_mul _
  have I2:Integrable (fun p:ℝ×ℝ=>4*(z p.1*srcX g φ p.2)) circle2:=
    (product_int z_cont (cont_X G H)).const_mul _
  have I3:Integrable (fun p:ℝ×ℝ=>2*rhoAll g φ*(srcY g φ p.1*srcX g φ p.2)) circle2:=
    (product_int (cont_Y G H) (cont_X G H)).const_mul _
  unfold zeroSeparated
  have I12:Integrable (fun p:ℝ×ℝ=>2*(srcX g φ p.1*srcX g φ p.2)-4*(z p.1*srcX g φ p.2)) circle2:=I1.sub I2
  rw [integral_sub I12 I3,integral_sub I1 I2]
  simp_rw [integral_const_mul,product_integral]
  unfold srcX srcY z
  rw [r_moment_j g φ G H,r_moment_w g φ G H,int_char]
  norm_num
  ring

-- The exact point expression with the original J phases.
lemma phase_one(g φ:ℝ)(p:ℝ×ℝ):
    Complex.exp (2*(g:ℂ)*(φ:ℂ)*(jac p.2-jac p.1))=
      eMinus g φ p.1*ePlus g φ p.2:=by
  unfold eMinus ePlus
  rw [←Complex.exp_add];congr 1;ring
lemma phase_two(g φ:ℝ)(p:ℝ×ℝ):
    Complex.exp (2*(g:ℂ)*(φ:ℂ)*(jac p.1+jac p.2))=
      ePlus g φ p.1*ePlus g φ p.2:=by
  unfold ePlus
  rw [←Complex.exp_add];congr 1;ring
lemma phase_back(g φ:ℝ)(p:ℝ×ℝ):
    Complex.exp (2*(g:ℂ)*(φ:ℂ)*(jac p.1-jac p.2))=
      ePlus g φ p.1*eMinus g φ p.2:=by
  unfold ePlus eMinus
  rw [←Complex.exp_add];congr 1;ring

theorem source_decomposition(g φ:ℝ)(p:ℝ×ℝ)(kp km k0:ℂ):
    let U:=w p.1;let V:=w p.2;let jx:=jac p.1;let jy:=jac p.2
    let rx:=rAll g φ p.1;let ry:=rAll g φ p.2
    let E1:=Complex.exp (2*(g:ℂ)*(φ:ℂ)*(jy-jx))
    let E2:=Complex.exp (2*(g:ℂ)*(φ:ℂ)*(jx+jy))
    let Em:=Complex.exp (2*(g:ℂ)*(φ:ℂ)*(jx-jy))
    reducedA U V jx jy rx ry E1 E2 kp k0+reducedR (z p.1) U V jx jy ry E1 kp k0+
      reducedB U V jy rx ry (rhoAll g φ) E1 Em kp km k0=
      plusSeparated g φ p*kp+minusSeparated g φ p*km+zeroSeparated g φ p*k0:=by
  dsimp only
  rw [phase_one,phase_two,phase_back]
  unfold reducedA reducedR reducedB plusSeparated minusSeparated zeroSeparated srcA srcB srcC srcD srcE srcF srcX srcY
  ring

#print axioms actual_plus_mass_zero
#print axioms actual_zero_mass_zero
#print axioms source_decomposition
end AdS5CFT4.Localization.CurvatureNotebookBessel
