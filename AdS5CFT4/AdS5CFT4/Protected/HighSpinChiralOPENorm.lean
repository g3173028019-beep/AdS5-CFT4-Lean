import AdS5CFT4.Protected.HighSpinChiralOPE

/-! Absolute coefficient of the selected free scalar chiral primary
three-point. The tensor two-point convention uses z·I(x)w,
not z·I(x)w divided by two. On our transverse axial slice its
value is 2, so the plane norm must be divided by 2^s.
The phase i^s drops from a modulus-squared coefficient. -/
noncomputable section
namespace AdS5CFT4.Protected.HighSpin
open Finset
open scoped BigOperators
def chiralTwo(d:ℕ)(κ:ℝ):ℝ:=
  (∑a:Fin d,∑b:Fin d,if a=b then κ^2 else 0)*2
lemma chiralTwo_read(d:ℕ)(κ:ℝ):chiralTwo d κ=2*(d:ℝ)*κ^2:=by
  unfold chiralTwo
  have E(a:Fin d):∑b:Fin d,(if a=b then κ^2 else 0)=κ^2:=by
    rw [sum_eq_single a]
    · simp
    · intro b hb H;simp [Ne.symm H]
    · simp
  simp_rw [E];simp;ring
def spinTwo(d s:ℕ)(κ:ℝ):ℝ:=(d:ℝ)*κ^2*(4:ℝ)^s*((2*s).factorial:ℝ)/(2:ℝ)^s
lemma spinTwo_read(d s:ℕ)(κ:ℝ):spinTwo d s κ=(d:ℝ)*κ^2*(2:ℝ)^s*((2*s).factorial:ℝ):=by
  unfold spinTwo
  rw [show (4:ℝ)^s=(2:ℝ)^s*(2:ℝ)^s by rw [←mul_pow];norm_num]
  field_simp
lemma spinTwo_pos(d s:ℕ)(hd:0<d)(κ:ℝ)(hk:0<κ):0<spinTwo d s κ:=by rw [spinTwo_read];positivity
/-- There are exactly four connected external-leg matchings: choose
one of the two Z legs and one of the two barred Z legs to connect
to J_s. The remaining two exterior legs must connect to each other. -/
theorem external_bijections:Fintype.card (Fin 2×Fin 2)=4:=by simp
def threeMagnitude(d s:ℕ)(κ:ℝ):ℝ:=4*(d:ℝ)*κ^3*(2:ℝ)^s*(s.factorial:ℝ)
def normalizedSquare(d s:ℕ)(κ:ℝ):ℝ:=(threeMagnitude d s κ)^2/((chiralTwo d κ)^2*spinTwo d s κ)
theorem normalized_chiral_free_OPE(d s:ℕ)(hd:0<d)(κ:ℝ)(hk:0<κ):
    normalizedSquare d s κ=4*(2:ℝ)^s/((d:ℝ)*((2*s).choose s:ℝ)):=by
  unfold normalizedSquare threeMagnitude
  rw [chiralTwo_read,spinTwo_read]
  have E:((2*s).choose s:ℝ)*(s.factorial:ℝ)^2=((2*s).factorial:ℝ):=by
    have N:=Nat.choose_mul_factorial_mul_factorial (n:=2*s) (k:=s) (by omega)
    rw [show 2*s-s=s by omega,Nat.mul_assoc,←pow_two] at N
    exact_mod_cast N
  have D:(d:ℝ)≠0:=by exact_mod_cast hd.ne'
  have K:κ≠0:=hk.ne'
  have F:((2*s).factorial:ℝ)≠0:=by positivity
  have C:((2*s).choose s:ℝ)≠0:=by exact_mod_cast (Nat.choose_pos (by omega:s≤2*s)).ne'
  have H: (4*(d:ℝ)*κ^3*(2:ℝ)^s*(s.factorial:ℝ))^2 =
      (4*(2:ℝ)^s/((d:ℝ)*((2*s).choose s:ℝ)))*((2*(d:ℝ)*κ^2)^2*((d:ℝ)*κ^2*(2:ℝ)^s*((2*s).factorial:ℝ))):=by
    rw [←E]
    field_simp [D,C]
    ring
  rw [H,mul_div_cancel_right₀]
  positivity
#print axioms chiralTwo_read
#print axioms spinTwo_read
#print axioms normalized_chiral_free_OPE
end AdS5CFT4.Protected.HighSpin
