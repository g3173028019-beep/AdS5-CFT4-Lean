import AdS5CFT4.Perturbative.MagnonNumberShell
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.Complex.Trigonometric
/-! # Actual positive mirror branch of the short central shell.
The physical input is the mirror double-Wick continuation p=iẼ,
E=iv (sign conventions are immaterial for the squared shell).
Use the actual previously computed degree-Q short central energy,
re-expressing Q*energy(g/Q,p) without importing the independent long
classical-string closure. This independently solves the continued complex dispersion for every
integer Q>0 and real v, and gives the original positive driving
weight, not a derivation of the interacting mirror TBA. -/
noncomputable section
namespace AdS5CFT4.Perturbative.MagnonRep.Mirror
open Real Complex
set_option backward.isDefEq.respectTransparency false
theorem physical_short_energy_formula {Q:ℕ} (N:0<Q) (g p:ℝ):
    (Q:ℝ)*energy (g/Q) p=Real.sqrt ((Q:ℝ)^2+16*g^2*Real.sin (p/2)^2):=by
  have P:0<(Q:ℝ):=by exact_mod_cast N
  symm
  apply (Real.sqrt_eq_iff_eq_sq (by positivity) (mul_nonneg P.le (energy_pos _ _).le)).2
  rw [mul_pow,energy_sq,charge_norm]
  field_simp [P.ne'] <;>ring
def massRadius (Q:ℕ) (v:ℝ):ℝ:=Real.sqrt ((Q:ℝ)^2+v^2)
def rapidity (g:ℝ) (Q:ℕ) (v:ℝ):ℝ:=massRadius Q v/(4*g)
def mirrorEnergy (g:ℝ) (Q:ℕ) (v:ℝ):ℝ:=2*Real.arsinh (rapidity g Q v)
theorem radius_square (Q:ℕ) (v:ℝ):massRadius Q v^2=(Q:ℝ)^2+v^2:=by unfold massRadius;rw [Real.sq_sqrt (by positivity)]
theorem radius_pos {Q:ℕ} (N:0<Q) (v:ℝ):0<massRadius Q v:=by
  have A:0<(Q:ℝ):=by exact_mod_cast N
  unfold massRadius;positivity
theorem rapidity_pos {g:ℝ} (G:0<g) {Q:ℕ} (N:0<Q) (v:ℝ):0<rapidity g Q v:=div_pos (radius_pos N v) (by positivity)
theorem mirror_pos {g:ℝ} (G:0<g) {Q:ℕ} (N:0<Q) (v:ℝ):0<mirrorEnergy g Q v:=by
  unfold mirrorEnergy
  exact mul_pos (by norm_num) (Real.arsinh_pos_iff.mpr (rapidity_pos G N v))
theorem mirror_sinh (g:ℝ) (Q:ℕ) (v:ℝ):Real.sinh (mirrorEnergy g Q v/2)=rapidity g Q v:=by unfold mirrorEnergy;rw [show 2*Real.arsinh (rapidity g Q v)/2=Real.arsinh (rapidity g Q v) by ring,sinh_arsinh]
theorem mirror_square_shell {g:ℝ} (G:0<g) (Q:ℕ) (v:ℝ):
    16*g^2*Real.sinh (mirrorEnergy g Q v/2)^2=(Q:ℝ)^2+v^2:=by
  rw [mirror_sinh]
  unfold rapidity
  rw [show 16*g^2*(massRadius Q v/(4*g))^2=massRadius Q v^2 by field_simp [G.ne'] <;>ring,
    radius_square]
theorem complex_wick_shell (g:ℝ) (Q:ℕ) (v e:ℝ):
    (((v:ℂ)*I)^2=(Q:ℂ)^2+16*(g:ℂ)^2*Complex.sin ((e:ℂ)*I/2)^2) ↔
      16*g^2*Real.sinh (e/2)^2=(Q:ℝ)^2+v^2:=by
  rw [show (e:ℂ)*I/2=((e/2:ℝ):ℂ)*I by push_cast;ring,Complex.sin_mul_I,←Complex.ofReal_sinh]
  rw [mul_pow,mul_pow,I_sq]
  constructor
  · intro H
    have K:16*(g:ℂ)^2*(Real.sinh (e/2):ℂ)^2=(Q:ℂ)^2+(v:ℂ)^2:=by linear_combination H
    exact_mod_cast K
  · intro H
    have E:16*(g:ℂ)^2*(Real.sinh (e/2):ℂ)^2=(Q:ℂ)^2+(v:ℂ)^2:=by exact_mod_cast H
    linear_combination E
theorem positive_mirror_unique {g:ℝ} (G:0<g) {Q:ℕ} (N:0<Q) (v:ℝ) {e:ℝ} (E:0≤e)
    (H:16*g^2*Real.sinh (e/2)^2=(Q:ℝ)^2+v^2):e=mirrorEnergy g Q v:=by
  have A:=mirror_square_shell G Q v
  have P:0<16*g^2:=by positivity
  have B:Real.sinh (e/2)^2=Real.sinh (mirrorEnergy g Q v/2)^2:=
    mul_left_cancel₀ P.ne' (H.trans A.symm)
  have C:= (sq_eq_sq₀ (Real.sinh_nonneg_iff.mpr (by positivity : 0≤e/2))
    (Real.sinh_nonneg_iff.mpr (div_nonneg (mirror_pos G N v).le (by norm_num)))).mp B
  have D:=Real.sinh_injective C
  linarith
def mirrorBase (g:ℝ) (Q:ℕ) (v:ℝ):ℝ:=rapidity g Q v+Real.sqrt (1+(rapidity g Q v)^2)
def mirrorWeight (g:ℝ) (Q L:ℕ) (v:ℝ):ℝ:=Real.exp (-(L:ℝ)*mirrorEnergy g Q v)
theorem mirrorWeight_pos (g:ℝ) (Q L:ℕ) (v:ℝ):0<mirrorWeight g Q L v:=Real.exp_pos _
theorem mirrorWeight_cont (g:ℝ) (Q L:ℕ):Continuous (mirrorWeight g Q L):=by
  have A:Continuous (massRadius Q):=by unfold massRadius;fun_prop
  have B:Continuous (rapidity g Q):=A.div_const _
  have C:Continuous (mirrorEnergy g Q):=(Real.continuous_arsinh.comp B).const_mul _
  exact Real.continuous_exp.comp (C.const_mul (-(L:ℝ)))
theorem mirrorWeight_pow (g:ℝ) (Q L:ℕ) (v:ℝ):mirrorWeight g Q L v=(mirrorBase g Q v^(2*L))⁻¹:=by
  unfold mirrorWeight mirrorEnergy mirrorBase
  rw [show -(L:ℝ)*(2*Real.arsinh (rapidity g Q v))= -(((2*L:ℕ):ℝ)*Real.arsinh (rapidity g Q v)) by push_cast;ring,
    Real.exp_neg,Real.exp_natCast_mul,Real.exp_arsinh]
theorem mirrorWeight_antitone {g:ℝ} (G:0<g) {Q:ℕ} (N:0<Q) {L M:ℕ} (H:L≤M) (v:ℝ):
    mirrorWeight g Q M v≤mirrorWeight g Q L v:=by
  unfold mirrorWeight
  apply Real.exp_le_exp.mpr
  have C:(L:ℝ)≤M:=by exact_mod_cast H
  have P:0≤mirrorEnergy g Q v:=(mirror_pos G N v).le
  nlinarith [mul_le_mul_of_nonneg_right C P]
end AdS5CFT4.Perturbative.MagnonRep.Mirror
#print axioms AdS5CFT4.Perturbative.MagnonRep.Mirror.complex_wick_shell
#print axioms AdS5CFT4.Perturbative.MagnonRep.Mirror.positive_mirror_unique
