import AdS5CFT4.SUSY.SurfaceNormalMode
/-! Actual radial Klein–Gordon indicial equation from the unit
AdS3 frame: sqrt(-g)g^{zz}=1/z, and sqrt(-g)=1/z³.
The repeated BF exponent is checked with its independent
logarithmic solution, not silently assumed the two powers
remain a basis. The physical Dirichlet source convention
selects the no-log branch at BF. -/
noncomputable section
open Real Matrix BigOperators
namespace AdS5CFT4.SUSY.SurfaceNormal
def ads3(z:ℝ):Matrix (Fin 3) (Fin 3) ℝ:=diagonal ![-1/z^2,1/z^2,1/z^2]
def inv3(z:ℝ):Matrix (Fin 3) (Fin 3) ℝ:=diagonal ![-z^2,z^2,z^2]
lemma inverse_read {z:ℝ}(hz:0<z):ads3 z*inv3 z=1:=by
 rw [ads3,inv3,Matrix.diagonal_mul_diagonal]
 ext i j;fin_cases i <;>fin_cases j <;>
 norm_num [Matrix.diagonal_apply,Matrix.one_apply] <;>field_simp [hz.ne']
lemma det_read3 {z:ℝ}(hz:0<z):-(ads3 z).det=1/z^6:=by
 rw [ads3,Matrix.det_diagonal,Fin.prod_univ_three]
 norm_num;field_simp [hz.ne']
lemma volume_read {z:ℝ}(hz:0<z):Real.sqrt (-(ads3 z).det)=1/z^3:=by
 rw [det_read3 hz,show (1:ℝ)/z^6=(1/z^3)^2 by ring,Real.sqrt_sq (by positivity)]
lemma weight_read {z:ℝ}(hz:0<z):Real.sqrt (-(ads3 z).det)*inv3 z 2 2=1/z:=by
 rw [volume_read hz]
 norm_num [inv3,Matrix.diagonal_apply]
 field_simp [hz.ne']

def radialPower(d z:ℝ):ℝ:=z^d
def powerFlux(d z:ℝ):ℝ:=d*z^(d-2)
lemma actual_flux_power(d:ℝ){z:ℝ}(hz:0<z):
 z⁻¹*deriv (radialPower d) z=powerFlux d z:=by
 have H:=Real.hasDerivAt_rpow_const (x:=z) (p:=d) (Or.inl hz.ne')
 unfold radialPower powerFlux
 have E:z^(d-2)=z^(d-1)/z:=by
  calc _=z^((d-1)-1):=by congr 1;ring
       _=_:=by rw [Real.rpow_sub hz,Real.rpow_one]
 rw [H.deriv,E]
 ring
lemma power_flux_jet(d:ℝ){z:ℝ}(hz:0<z):
 HasDerivAt (powerFlux d) (d*(d-2)*z^(d-3)) z:=by
 have H:=Real.hasDerivAt_rpow_const (x:=z) (p:=d-2) (Or.inl hz.ne')
 apply (H.const_mul d).congr_deriv
 rw [show d-2-1=d-3 by ring]
 ring
lemma actual_power_operator(d:ℝ){z:ℝ}(hz:0<z):
 z^3*deriv (powerFlux d) z=d*(d-2)*radialPower d z:=by
 rw [(power_flux_jet d hz).deriv]
 unfold radialPower
 have E:z^3*z^(d-3)=z^d:=by
  rw [←Real.rpow_natCast z 3,←Real.rpow_add hz]
  congr 1;push_cast;ring
 calc _=d*(d-2)*(z^3*z^(d-3)):=by ring
      _=_:=by rw [E]
theorem actual_indicial(n:ℤ)(d:ℝ){z:ℝ}(hz:0<z):
 z^3*deriv (powerFlux d) z-massSq n*radialPower d z=0↔d*(d-2)=massSq n:=by
 rw [actual_power_operator d hz,←sub_mul,mul_eq_zero]
 have hp:0<radialPower d z:=Real.rpow_pos_of_pos hz _
 simp [hp.ne',sub_eq_zero]

def BFLog(z:ℝ):ℝ:=z*log z
def logFlux(z:ℝ):ℝ:=(log z+1)/z
lemma BF_log_jet {z:ℝ}(hz:0<z):HasDerivAt BFLog (log z+1) z:=by
 have H:HasDerivAt log z⁻¹ z:=Real.hasDerivAt_log hz.ne'
 apply ((hasDerivAt_id' z).mul H).congr_deriv
 field_simp [hz.ne']
lemma actual_log_flux {z:ℝ}(hz:0<z):z⁻¹*deriv BFLog z=logFlux z:=by
 rw [(BF_log_jet hz).deriv,logFlux];ring
lemma log_flux_jet {z:ℝ}(hz:0<z):HasDerivAt logFlux (-log z/z^2) z:=by
 have H:HasDerivAt log z⁻¹ z:=Real.hasDerivAt_log hz.ne'
 apply ((H.add_const 1).div (hasDerivAt_id' z) hz.ne').congr_deriv
 field_simp [hz.ne'] <;>ring
theorem actual_BF_log {z:ℝ}(hz:0<z):
 z^3*deriv logFlux z-massSq 0*BFLog z=0:=by
 rw [(log_flux_jet hz).deriv]
 norm_num [massSq,BFLog];field_simp [hz.ne'];ring
theorem log_not_power:¬∃a:ℝ,∀z:ℝ,0<z→BFLog z=a*z:=by
 rintro ⟨a,h⟩
 have H:=h 1 (by norm_num)
 norm_num [BFLog] at H
 have K:=h (Real.exp 1) (Real.exp_pos _)
 rw [←H,zero_mul,BFLog,Real.log_exp,mul_one] at K
 exact (Real.exp_pos 1).ne' K
#print axioms weight_read
#print axioms actual_indicial
#print axioms actual_BF_log
#print axioms log_not_power
end AdS5CFT4.SUSY.SurfaceNormal
