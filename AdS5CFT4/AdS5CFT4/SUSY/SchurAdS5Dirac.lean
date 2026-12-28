import AdS5CFT4.SUSY.SchurAdS5Connection
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
/-! Actual radial zero-boundary-momentum massive Dirac mode in AdS5.
The spin connection term is taken from the verified torsion-free
coframe, not inserted by hand. Radial normalizable dimension branch
is the larger exponent (as in standard quantization); no full global
spinor boundary value problem is assumed solved. -/
noncomputable section
namespace AdS5CFT4.SUSY.SchurKK
open Matrix Real
abbrev SV:=Spin→ℂ
def DRad(L m z:ℝ)(v dv:SV):SV:=
 (z/L:ℝ) • ((Γ 0)*ᵥ dv)+(∑μ:Fin 5,((z:ℂ)/(L:ℂ)) • (Γ μ*spinConn z μ))*ᵥv-m • v
theorem actual_radial_op(L m z:ℝ)(Z:z≠0)(v dv:SV):
 DRad L m z v dv=(z/L:ℝ) • ((Γ 0)*ᵥdv)+(-2/L:ℝ) • ((Γ 0)*ᵥv)-m • v:=by
 unfold DRad;rw [actual_dirac_connection L z Z,Matrix.smul_mulVec]
 have E:((-2/L:ℝ):ℂ)= -2/(L:ℂ):=by push_cast;rfl
 rw [←E];rfl
def spinWave(d:ℝ)(v:SV)(z:ℝ):SV:=(z^d:ℝ) • v
theorem actual_wave_derivative(d:ℝ)(v:SV){z:ℝ}(H:0<z):
 HasDerivAt (spinWave d v) ((d*z^(d-1):ℝ) • v) z:=
 (Real.hasDerivAt_rpow_const (Or.inl H.ne')).smul_const v
theorem literal_radial_eigen{L z:ℝ}(HL:0<L)(HZ:0<z)(m d s:ℝ)(v:SV)
 (eig:(Γ 0)*ᵥv=s • v):
 DRad L m z (spinWave d v z) (deriv (spinWave d v) z)=
 (z^d*((d-2)*s/L-m):ℝ) • v:=by
 rw [actual_radial_op L m z HZ.ne',(actual_wave_derivative d v HZ).deriv]
 unfold spinWave
 rw [Matrix.mulVec_smul,Matrix.mulVec_smul,eig]
 simp only [smul_smul,←add_smul,←sub_smul]
 congr 1
 have H:z*z^(d-1)=z^d:=by
   calc _=z^(1:ℝ)*z^(d-1):=by rw [Real.rpow_one]
        _=_:=by rw [←Real.rpow_add HZ];congr 1;ring
 calc _=(d*s/L)*(z*z^(d-1))+(-2/L)*(z^d*s)-m*z^d:=by ring
      _=_:=by rw [H];ring
theorem actual_mass_condition {L z:ℝ}(HL:0<L)(HZ:0<z)(m d s:ℝ)(v:SV)
 (hv:v≠0)(eig:(Γ 0)*ᵥv=s • v):
 DRad L m z (spinWave d v z) (deriv (spinWave d v) z)=0 ↔ (d-2)*s=m*L:=by
 rw [literal_radial_eigen HL HZ m d s v eig]
 constructor
 · intro H
   have E:((d-2)*s/L-m)=0:=by
     have Q:= (smul_eq_zero.mp H).resolve_right hv
     exact (mul_eq_zero.mp Q).resolve_left (Real.rpow_pos_of_pos HZ _).ne'
   exact (div_eq_iff HL.ne').mp (sub_eq_zero.mp E)
 · intro E
   rw [show (d-2)*s/L=m from (div_eq_iff HL.ne').mpr E,sub_self,mul_zero,zero_smul]
def plusVector:SV:=Pi.single (Sum.inl (0:Two)) 1
def minusVector:SV:=Pi.single (Sum.inr (0:Two)) 1
theorem plus_nonzero:plusVector≠0:=by
 intro H
 have T:=congrFun H (Sum.inl (0:Two));simp [plusVector] at T
theorem minus_nonzero:minusVector≠0:=by
 intro H
 have T:=congrFun H (Sum.inr (0:Two));simp [minusVector] at T
theorem plus_eigen:(Γ 0)*ᵥplusVector=(1:ℝ) • plusVector:=by
 ext i;rcases i with i|i <;>fin_cases i <;>simp [Γ,radial,plusVector,Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Fin.sum_univ_two,Matrix.one_apply]
theorem minus_eigen:(Γ 0)*ᵥminusVector=(-1:ℝ) • minusVector:=by
 ext i;rcases i with i|i <;>fin_cases i <;>simp [Γ,radial,minusVector,Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Fin.sum_univ_two,Matrix.one_apply]
theorem two_rates{L z:ℝ}(HL:0<L)(HZ:0<z)(m:ℝ):
 DRad L m z (spinWave (2+m*L) plusVector z) (deriv (spinWave (2+m*L) plusVector) z)=0 ∧
 DRad L m z (spinWave (2-m*L) minusVector z) (deriv (spinWave (2-m*L) minusVector) z)=0:=by
 constructor
 · exact (actual_mass_condition HL HZ m _ 1 plusVector plus_nonzero plus_eigen).mpr (by ring)
 · exact (actual_mass_condition HL HZ m _ (-1) minusVector minus_nonzero minus_eigen).mpr (by ring)
def standardDim(m L:ℝ):ℝ:=max (2+m*L) (2-m*L)
theorem standard_mass_dim(m L:ℝ):standardDim m L=2+|m*L|:=by
 unfold standardDim
 by_cases H:0≤m*L
 · rw [abs_of_nonneg H,max_eq_left (by linarith)]
 · have Q:m*L≤0:=le_of_not_ge H
   rw [abs_of_nonpos Q,max_eq_right (by linarith)];ring
theorem schur_tower_spinor {m L:ℝ}(n:ℕ)(H:|m*L|=(n:ℝ)+1/2):
 standardDim m L=(n:ℝ)+5/2:=by rw [standard_mass_dim,H];ring
#print axioms actual_mass_condition
#print axioms two_rates
#print axioms schur_tower_spinor
end AdS5CFT4.SUSY.SchurKK
