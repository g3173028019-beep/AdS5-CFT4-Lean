import AdS5CFT4.Perturbative.FluxTubeScalarDispersion
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma

/-! Source Basso–Sever–Vieira arXiv:1306.2058 (7), general
conformal-spin analytic one-loop spectrum, with spin 1/2 scalar,
1 fermion and 3/2 gluon. This is a physical spectral input for
non-scalar excitations, not the scalar coordinate operator applied
to other fields. Read the excitation gap using the genuine Gamma
logarithmic derivative recurrence. -/
noncomputable section
namespace AdS5CFT4.Perturbative.FluxTube
open Real

def zp(s p:ℝ):ℂ:=(s:ℂ)+Complex.I*(p:ℂ)/2
def zm(s p:ℝ):ℂ:=(s:ℂ)-Complex.I*(p:ℂ)/2
def analyticGamma(g s p:ℝ):ℂ:=
    2*(g:ℂ)^2*(Complex.digamma (zp s p)+Complex.digamma (zm s p)-2*Complex.digamma 1)

theorem zp_re(s p:ℝ):(zp s p).re=s:=by unfold zp;simp [Complex.mul_re,Complex.div_re]
theorem zm_re(s p:ℝ):(zm s p).re=s:=by unfold zm;simp [Complex.mul_re,Complex.div_re]

theorem no_pole {z:ℂ}(Z:0<z.re)(n:ℕ):z≠-(n:ℂ):=by
  intro E;rw [E,Complex.neg_re,Complex.natCast_re] at Z
  linarith [Nat.cast_nonneg (α:=ℝ) n]

theorem inverse_pair {s:ℝ}(S:0<s)(p:ℝ):
    (zp s p)⁻¹+(zm s p)⁻¹=(2*s/(s^2+(p/2)^2):ℝ):=by
  have P:zp s p≠0:=by simpa using no_pole (show 0<(zp s p).re by rw [zp_re];exact S) 0
  have M:zm s p≠0:=by simpa using no_pole (show 0<(zm s p).re by rw [zm_re];exact S) 0
  have D:zp s p*zm s p=((s^2+(p/2)^2:ℝ):ℂ):=by
    unfold zp zm;push_cast;ring_nf;norm_num [Complex.I_sq] <;>ring
  calc
    _=(zp s p+zm s p)/(zp s p*zm s p):=by field_simp [P,M];ring
    _=_:=by rw [D,show zp s p+zm s p=(2*s:ℝ) by unfold zp zm;push_cast;ring]
            push_cast;rfl

theorem actual_spin_step(g:ℝ){s:ℝ}(S:0<s)(p:ℝ):
    analyticGamma g (s+1) p-analyticGamma g s p=(4*g^2*s/(s^2+(p/2)^2):ℝ):=by
  have P:zp (s+1) p=zp s p+1:=by unfold zp;push_cast;ring
  have M:zm (s+1) p=zm s p+1:=by unfold zm;push_cast;ring
  have ZP:0<(zp s p).re:=by rw [zp_re];exact S
  have ZM:0<(zm s p).re:=by rw [zm_re];exact S
  unfold analyticGamma
  rw [P,M,Complex.digamma_apply_add_one _ (no_pole ZP),Complex.digamma_apply_add_one _ (no_pole ZM)]
  calc
    _=2*(g:ℂ)^2*((zp s p)⁻¹+(zm s p)⁻¹):=by ring
    _=_:=by rw [inverse_pair S];push_cast;ring

theorem actual_gluon_scalar_gap(g p:ℝ):
    analyticGamma g (3/2) p-analyticGamma g (1/2) p=(8*g^2/(1+p^2):ℝ):=by
  have A:=actual_spin_step g (s:=1/2) (by norm_num) p
  rw [show (1/2:ℝ)+1=3/2 by norm_num] at A
  rw [A];congr 1
  field_simp [show 1+p^2≠0 by positivity] <;>ring

theorem scalar_analytic_zero(g:ℝ):analyticGamma g (1/2) 0=(gamma g 0:ℂ):=by
  unfold analyticGamma zp zm
  norm_num only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat,Complex.ofReal_zero,
    mul_zero,zero_div,add_zero,sub_zero]
  rw [Complex.digamma_one_half,Complex.digamma_one,actual_scalar_bands]
  simp [Regge.band]
  ring

theorem fermion_analytic_zero(g:ℝ):analyticGamma g 1 0=0:=by
  unfold analyticGamma zp zm
  simp <;>ring <;>simp

theorem gluon_analytic_zero(g:ℝ):
    analyticGamma g (3/2) 0=(8*g^2*(1-log 2):ℝ):=by
  have A:=actual_gluon_scalar_gap g 0
  rw [scalar_analytic_zero,actual_scalar_bands] at A
  simp [Regge.band] at A
  have E:Complex.log 2=(Real.log 2:ℂ):=by
    simpa only [Complex.ofReal_ofNat] using (Complex.ofReal_log (by norm_num : 0≤(2:ℝ))).symm
  rw [E] at A
  push_cast
  linear_combination A

#print axioms actual_gluon_scalar_gap
#print axioms scalar_analytic_zero
#print axioms gluon_analytic_zero
end AdS5CFT4.Perturbative.FluxTube
