import AdS5CFT4.SUSY.PWMMFermionMass
/-! Actual signed mass decomposition on every finite-colour orbital
eigenspace. The complexified Weyl spinor has the two Pauli-orbital
branches; signs distinguish opposite Dirac frequencies, not an
independent real doubling of Majorana fermions. -/
noncomputable section
namespace AdS5CFT4.SUSY.IIBSpin.PWMM
open AdS5CFT4.SUSY.PWMM (α)
def high(k l:ℕ)(P:Ψ k):Ψ k:=((2*(l:ℂ)+1)⁻¹) • (Tspin k P+((l:ℂ)+1) • P)
def low(k l:ℕ)(P:Ψ k):Ψ k:=((2*(l:ℂ)+1)⁻¹) • ((l:ℂ) • P-Tspin k P)
lemma denom_ne(l:ℕ):(2*(l:ℂ)+1)≠0:=by
 intro H
 have E:=congrArg Complex.re H
 simp at E
 linarith [Nat.cast_nonneg (α:=ℝ) l]
theorem actual_spin_decompose(k l:ℕ)(P:Ψ k):high k l P+low k l P=P:=by
 unfold high low
 rw [←smul_add, show Tspin k P+((l:ℂ)+1) • P+((l:ℂ) • P-Tspin k P)=(2*(l:ℂ)+1) • P by module,
  smul_smul,inv_mul_cancel₀ (denom_ne l),one_smul]
lemma orbital_quadratic(k l:ℕ)(P:Ψ k)(h:Cspin k P=((l:ℂ)*(l+1)) • P):
 Tspin k (Tspin k P)=((l:ℂ)*(l+1)) • P-Tspin k P:=by
 have H:=congrArg (fun A:Op k=>A P) (actual_spin_orbital k)
 change Tspin k (Tspin k P)+Tspin k P=Cspin k P at H
 rw [h] at H
 exact eq_sub_of_add_eq H
theorem actual_high_eigen(k l:ℕ)(P:Ψ k)(h:Cspin k P=((l:ℂ)*(l+1)) • P):
 Tspin k (high k l P)=(l:ℂ) • high k l P:=by
 unfold high
 rw [map_smul,map_add,map_smul,orbital_quadratic k l P h,smul_smul]
 rw [show ((l:ℂ)*(l+1)) • P-Tspin k P+((l:ℂ)+1) • Tspin k P =
    (l:ℂ) • (Tspin k P+((l:ℂ)+1) • P) by module,smul_smul,mul_comm ((2*(l:ℂ)+1)⁻¹)]
theorem actual_low_eigen(k l:ℕ)(P:Ψ k)(h:Cspin k P=((l:ℂ)*(l+1)) • P):
 Tspin k (low k l P)=(-(l:ℂ)-1) • low k l P:=by
 unfold low
 rw [map_smul,map_sub,map_smul,orbital_quadratic k l P h,smul_smul]
 rw [show (l:ℂ) • Tspin k P-(((l:ℂ)*(l+1)) • P-Tspin k P)=
    (-(l:ℂ)-1) • ((l:ℂ) • P-Tspin k P) by module,smul_smul,mul_comm ((2*(l:ℂ)+1)⁻¹)]
theorem actual_signed_high(R:ℝ)(hr:R≠0)(k l:ℕ)(P:Ψ k)(h:Cspin k P=((l:ℂ)*(l+1)) • P):
 signedMass R k (high k l P)=(((2*(l:ℂ)+3/2)/(R:ℂ))) • high k l P:=by
 change α R • Tspin k (high k l P)+(fermionMass R:ℂ) • high k l P=_
 rw [actual_high_eigen k l P h,smul_smul,←add_smul]
 congr 1
 simp only [α,fermionMass,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_ofNat]
 have hR:(R:ℂ)≠0:=by exact_mod_cast hr
 field_simp [hR] <;>ring
theorem actual_signed_low(R:ℝ)(hr:R≠0)(k l:ℕ)(P:Ψ k)(h:Cspin k P=((l:ℂ)*(l+1)) • P):
 signedMass R k (low k l P)=(-((2*(l:ℂ)+1/2)/(R:ℂ))) • low k l P:=by
 change α R • Tspin k (low k l P)+(fermionMass R:ℂ) • low k l P=_
 rw [actual_low_eigen k l P h,smul_smul,←add_smul]
 congr 1
 simp only [α,fermionMass,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_ofNat]
 have hR:(R:ℂ)≠0:=by exact_mod_cast hr
 field_simp [hR] <;>ring
#print axioms actual_spin_decompose
#print axioms actual_high_eigen
#print axioms actual_low_eigen
#print axioms actual_signed_high
#print axioms actual_signed_low
end AdS5CFT4.SUSY.IIBSpin.PWMM
