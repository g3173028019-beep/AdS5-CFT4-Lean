import AdS5CFT4.Protected.EqualCubicShellBarnes
import AdS5CFT4.Protected.GlobalCubicConnectedPair
noncomputable section
namespace AdS5CFT4.Protected.EqualCubicShell
open Real MeasureTheory
open AdS5CFT4.SUSY.BetaContour (freq)
open AdS5CFT4.Protected.GlobalQuartic (energyRead physical_energy_shift)
open AdS5CFT4.Protected.GlobalCubicExchange (connectedRadial actual_connected_radial)

def contactMellin(p q r s:ℝ):ℝ:=π^2*Gamma ((p+q+r+s)/2-2)/(2*Gamma p*Gamma q*Gamma r*Gamma s)
def exchangeScale(d:ℝ):ℝ:=contactMellin (d-1) (d-1) d d/(4*(d-1)^2*contactMellin d d d d)
/-- The genuinely lowered contact weights and Γab shift restore the same original external gamma measure. -/
theorem actual_exchangeScale{d:ℝ}(hd:3≤d):exchangeScale d=1/(4*(2*d-3)):=by
 have A:0<d-1:=by linarith
 have B:0<2*d-3:=by linarith
 unfold exchangeScale contactMellin
 rw [show ((d-1)+(d-1)+d+d)/2-2=2*d-3 by ring,show (d+d+d+d)/2-2=2*d-2 by ring,
   show Gamma d=(d-1)*Gamma (d-1) by convert Gamma_add_one A.ne' using 1 <;>congr 1 <;>ring,
   show Gamma (2*d-2)=(2*d-3)*Gamma (2*d-3) by convert Gamma_add_one B.ne' using 1 <;>congr 1 <;>ring]
 field_simp [pi_ne_zero,A.ne',B.ne',(Gamma_pos_of_pos A).ne',(Gamma_pos_of_pos B).ne'] <;>ring
/-- Effective quartic Mellin kernel of the three canonical exchange channels, with the actual −g²L² source sign. The standard exterior equal-weight Γ measure is factored out. -/
def sourceM(L d g:ℝ)(x y z:ℂ):ℂ:=((-g^2*L^2*exchangeScale d:ℝ):ℂ)*((x-1)⁻¹+(y-1)⁻¹+(z-1)⁻¹)
def fullShell(L d g t:ℝ):ℂ:=base d t*sourceM L d g 0 ((a d:ℂ)+freq t) ((a d:ℂ)-freq t)
lemma actual_source_shell(L d g t:ℝ):fullShell L d g t=((g^2*L^2*exchangeScale d:ℝ):ℂ)*shell d t:=by
 unfold fullShell sourceM shell zPlus zMinus
 norm_num only [zero_sub,inv_neg,inv_one,Complex.ofReal_neg]
 rw [show (a d:ℂ)+freq t-1=(a d:ℂ)-1+freq t by ring,show (a d:ℂ)-freq t-1=(a d:ℂ)-1-freq t by ring]
 push_cast;ring
lemma actual_shell_ratio{d:ℝ}(hd:3≤d):((∫y,shell d y)/(i0 d:ℂ)).re=1-2*((2*d-1)/(d-1)^2):=by
 have P : 0 < i0 d := by
  unfold i0
  exact div_pos (pow_pos (Gamma_pos_of_pos (show 0<d by linarith)) 4) (Gamma_pos_of_pos (show 0<2*d by linarith))
 rw [actual_shell_integral hd,mul_comm,mul_div_cancel_right₀ _ (show (i0 d:ℂ)≠0 by exact_mod_cast P.ne')]
 push_cast <;> simp
 have HH:((2*(d:ℂ)-1)/((d:ℂ)-1)^2)=(((2*d-1)/(d-1)^2:ℝ):ℂ):=by push_cast <;>rfl
 rw [HH,Complex.ofReal_re]
def boundaryRead(L d g:ℝ):ℝ:=energyRead L d 1 2*((∫t,fullShell L d g t)/(i0 d:ℂ)).re
/-- Actual complete canonical connected Fock coefficient equals the independently measured three-channel first-shell Mellin log coefficient, in the stated regular exchange / contact-log physical convention. -/
theorem actual_boundary_Fock{L d:ℝ}(hL:0<L)(hd:3≤d)(g:ℝ):boundaryRead L d g=connectedRadial L d hd g:=by
 unfold boundaryRead
 simp_rw [actual_source_shell]
 rw [integral_const_mul,mul_div_assoc,Complex.mul_re]
 simp only [Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
 rw [actual_shell_ratio hd,actual_exchangeScale hd,(physical_energy_shift hL (by linarith:2≤d) 1).2.2,actual_connected_radial hL hd]
 field_simp [hL.ne',pi_ne_zero,show 2*d-1≠0 by linarith,show d-1≠0 by linarith,show 2*d-3≠0 by linarith] <;>ring_nf
 rw [show 3-d*8+d^2*4=(-1+d*2)*(-3+d*2) by ring,mul_inv_rev]
 field_simp [show -1+d*2≠0 by linarith,show -3+d*2≠0 by linarith] <;>ring
#print axioms actual_exchangeScale
#print axioms actual_boundary_Fock
end AdS5CFT4.Protected.EqualCubicShell
