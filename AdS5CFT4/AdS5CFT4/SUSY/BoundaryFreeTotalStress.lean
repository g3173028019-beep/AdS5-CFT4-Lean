import AdS5CFT4.SUSY.BoundaryFreeFermionDisplacement
import AdS5CFT4.SUSY.BoundaryFreeMaxwellStress
/-! Regular NS5-like halfspace at free Gaussian coupling: three N
and three D real scalars, canonical Maxwell polarizations, and
the real MW kinetic multiplet. Adjoints independently run over
orthonormal color components. This gives the independent physical
free contribution to the displacement two-point coefficient; the
Nahm-pole classical and quantum corrections are not included. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.BoundaryFree
def singleColorD(r:ℝ):ℂ:=
 3*(wickD_N (axis r):ℂ)+3*(wickD_D (r^2):ℂ)+
 (wickD_Maxwell (axis r):ℂ)+realDisplacement r
theorem actual_single_color {r:ℝ}(h:0<r):
 singleColorD r=15/((Real.pi:ℂ)^4*(r:ℂ)^8):=by
 unfold singleColorD
 rw [actual_N_displacement h,actual_D_displacement h,actual_maxwell_displacement h,actual_real_stress r h.ne']
 push_cast
 have hr:(r:ℂ)≠0:=Complex.ofReal_ne_zero.mpr h.ne'
 have hp:(Real.pi:ℂ)≠0:=Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
 field_simp [hp,hr] <;>ring
def finiteColorD(I:Type*)[Fintype I](r:ℝ):ℂ:=∑_:I,singleColorD r
theorem actual_finite_color(I:Type*)[Fintype I]{r:ℝ}(h:0<r):
 finiteColorD I r=15*(Fintype.card I:ℂ)/((Real.pi:ℂ)^4*(r:ℂ)^8):=by
 simp [finiteColorD,actual_single_color h,nsmul_eq_mul]
 ring
theorem actual_SU(N:ℕ)(hN:1≤N){r:ℝ}(h:0<r):
 finiteColorD (Fin (N^2-1)) r=15*((N:ℂ)^2-1)/((Real.pi:ℂ)^4*(r:ℂ)^8):=by
 rw [actual_finite_color _ h,Fintype.card_fin,Nat.cast_sub (by exact Nat.one_le_pow _ _ hN),Nat.cast_pow,Nat.cast_one]
#print axioms actual_single_color
#print axioms actual_finite_color
#print axioms actual_SU
end AdS5CFT4.SUSY.BoundaryFree
