import AdS5CFT4.SUSY.HooftLineSpinSpectrum
/-! Explicit chiral zero modes in positive integral magnetic flux
p=N+1. The N+1 distinct azimuthal numbers are k=0,...,N,
and the two endpoint powers are measured from the actual operator.
This checks the modes, not completeness of the Hilbert domain. -/
noncomputable section
namespace AdS5CFT4.SUSY.HooftLine
open AdS4CFT3.GlobalSpectrum (prefactor logPrefactor prefactor_hasDerivAt)
def spinZero(N:ℕ)(k:Fin (N+1))(u:ℝ):ℝ:=prefactor (N-k.val) k.val u
theorem spin_zero_positive(N:ℕ)(k:Fin (N+1)){u:ℝ}(h:0<u)(q:u<1):
 0<spinZero N k u:=by
 unfold spinZero prefactor
 exact mul_pos (Real.rpow_pos_of_pos h _) (Real.rpow_pos_of_pos (sub_pos.mpr q) _)
theorem actual_chiral_zero(N:ℕ)(k:Fin (N+1)){u:ℝ}(h:0<u)(q:u<1):
 spinFirst (-1) ((N:ℝ)+1) ((k.val:ℝ)+1/2) (spinZero N k) u=0:=by
 have D:=prefactor_hasDerivAt (N-k.val) k.val h q
 unfold spinFirst spinZero
 rw [D.deriv]
 rw [←mul_assoc,←add_mul]
 suffices H:spinA u*logPrefactor ((N:ℝ)-k.val) k.val u+(spinB u+-1*spinC ((N:ℝ)+1) ((k.val:ℝ)+1/2) u)=0 by
  rw [H,zero_mul]
 unfold logPrefactor spinB spinC
 have A:=spinA_sq h q
 have nz:spinA u≠0:=(spinA_pos h q).ne'
 have nz':1-u≠0:=(sub_pos.mpr q).ne'
 field_simp [nz,h.ne',nz']
 unfold w at A
 linear_combination (8*(k.val:ℝ)-8*(N:ℝ)*u)*A
theorem actual_zero_shell(N:ℕ)(k:Fin (N+1)):
 j (N:ℤ) (k.val:ℤ) 0=(N:ℝ)/2:=by
 have H:k.val≤N:=by omega
 unfold j shell a b
 rw [show (k.val:ℤ)-(N:ℤ)=-((N-k.val:ℕ):ℤ) by omega,Int.natAbs_neg]
 simp only [Int.natAbs_natCast,Nat.cast_zero,add_zero]
 rw [Nat.cast_sub H]
 ring
-- For a positive flux p=N+1 the shifted j=N/2 mode has no S² mass.
theorem actual_zero_mass(N:ℕ)(k:Fin (N+1)):
 spinSq ((N:ℤ)+1) (j (N:ℤ) (k.val:ℤ) 0)=0:=by
 rw [actual_zero_shell];unfold spinSq;push_cast;ring
#print axioms spin_zero_positive
#print axioms actual_chiral_zero
#print axioms actual_zero_shell
#print axioms actual_zero_mass
end AdS5CFT4.SUSY.HooftLine
