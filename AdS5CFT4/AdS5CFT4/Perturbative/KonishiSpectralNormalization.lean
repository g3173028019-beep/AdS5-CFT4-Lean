import AdS5CFT4.Perturbative.KonishiInclusiveRG
import AdS5CFT4.Protected.ScalarKLRetardedSubtracted

/-! The actual unit-position CFT scalar spectral density has already
been derived by the Protected lane and its UV-subtracted retarded
cut rigorously obtained for every d>1. Reuse its rhoFactor, not a
new formal Fourier guess. Here calculate the finite position versus
inclusive-rate normalization at the Konishi anomalous dimension. -/
noncomputable section
namespace AdS5CFT4.Perturbative.KonishiSpectral
open Real Filter Set
open scoped Topology
open AdS5CFT4.Protected.ScalarKL
open InclusiveBPS (punct id_lim logReg scaled_reg)

def spectralUnit (δ L:ℝ) :=
  (rhoFactor (2+δ)/rhoFactor 2)*exp (δ*L)

def logUnit (δ L:ℝ) :=
  δ*(L-log 4+2*eulerMascheroniConstant)-log (1+δ)-2*logReg δ

theorem rho_at_two : rhoFactor 2=π^2:=by
  unfold rhoFactor
  norm_num [Gamma_one,Gamma_two,Real.rpow_natCast]

theorem actual_unit_as_exp {δ L:ℝ} (h:|δ|<1/2) :
    spectralUnit δ L=exp (logUnit δ L) := by
  have H:=abs_lt.mp h
  have P:0<1+δ:=by linarith
  have G:0<Gamma (1+δ):=Gamma_pos_of_pos P
  have A:0<π^2:=sq_pos_of_pos pi_pos
  unfold spectralUnit logUnit logReg
  rw [rho_at_two]
  unfold rhoFactor
  rw [show 2+δ-1=1+δ by ring,show 2+δ=1+δ+1 by ring,Gamma_add_one P.ne',
    show 1+δ+1=2+δ by ring,Real.rpow_add (by norm_num:0<(4:ℝ)),
    show (4:ℝ)^(2:ℝ)=16 by norm_num]
  rw [show δ*(L-log 4+2*eulerMascheroniConstant)-log (1+δ)-
    2*(log (Gamma (1+δ))+eulerMascheroniConstant*δ)=
      -(log 4*δ)+δ*L-log (1+δ)-2*log (Gamma (1+δ)) by ring,
    exp_sub,exp_sub,exp_add,exp_neg,exp_log P,
    ←Real.rpow_def_of_pos (by norm_num:0<(4:ℝ)),show 2*log (Gamma (1+δ))=log (Gamma (1+δ))*2 by ring,
    ←Real.rpow_def_of_pos G]
  field_simp [A.ne',P.ne',G.ne',Real.rpow_pos_of_pos (by norm_num:0<(4:ℝ)) _ |>.ne'] <;> ring <;> norm_num [Real.rpow_natCast]

theorem logReg_deriv_zero : HasDerivAt logReg 0 0 := by
  apply hasDerivAt_iff_tendsto_slope.mpr
  have G:=scaled_reg 1
  simp only [one_mul,one_pow,mul_one] at G
  have H:=G.mul id_lim
  simp only [mul_zero] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have D:δ≠0:=hδ
  have Z:logReg 0=0:=by simp [logReg,Gamma_one]
  rw [show slope logReg 0 δ=logReg δ/δ by simp [slope,Z,div_eq_mul_inv,mul_comm]]
  field_simp [D]

theorem logUnit_deriv (L:ℝ) :
    HasDerivAt (fun δ=>logUnit δ L) (L-log 4+2*eulerMascheroniConstant-1) 0 := by
  have A:HasDerivAt (fun δ:ℝ=>log (1+δ)) 1 0:=by
    have B:HasDerivAt (fun δ:ℝ=>1+δ) 1 0:=by
      convert (hasDerivAt_id (0:ℝ)).const_add 1 using 1
      funext δ;rfl
    have T:=Real.hasDerivAt_log (x:=1+0) (by norm_num)
    convert T.comp 0 B using 1 <;>norm_num
    funext δ;rfl
  have E:=(((hasDerivAt_id (0:ℝ)).mul_const (L-log 4+2*eulerMascheroniConstant)).sub A).sub
    (logReg_deriv_zero.const_mul 2)
  convert E using 1
  · funext δ; rfl
  · simp

theorem actual_unit_deriv (L:ℝ) :
    HasDerivAt (fun δ=>spectralUnit δ L) (L-log 4+2*eulerMascheroniConstant-1) 0 := by
  have H:logUnit 0 L=0:=by simp [logUnit,logReg,Gamma_one]
  have A:HasDerivAt (fun δ=>exp (logUnit δ L)) (L-log 4+2*eulerMascheroniConstant-1) 0:=by
    have E:=(logUnit_deriv L).exp
    simpa [H] using E
  apply A.congr_of_eventuallyEq
  have E:∀ᶠ δ:ℝ in 𝓝 0,|δ|<1/2 := by
    have C:Tendsto (fun δ:ℝ=>|δ|) (𝓝 0) (𝓝 0):=by
      have T:Tendsto abs (𝓝 (0:ℝ)) (𝓝 |(0:ℝ)|):=continuous_abs.continuousAt.tendsto
      simpa only [abs_zero] using T
    exact C.eventually_lt_const (by norm_num)
  filter_upwards [E] with δ hδ
  exact actual_unit_as_exp (L:=L) hδ

#print axioms actual_unit_as_exp
#print axioms actual_unit_deriv
end AdS5CFT4.Perturbative.KonishiSpectral
