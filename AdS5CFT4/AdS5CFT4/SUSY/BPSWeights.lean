import AdS5CFT4.SUSY.BPSBound
import AdS5CFT4.SUSY.ScalarIsometry
import AdS5CFT4.Protected.KKProtectedBridge

/-! # One R circle on the supercharges, the scalar six and the S⁵/CFT comparison
The SU(4) lift diag(g,g,conj(g),conj(g)) rotates the first real scalar plane
by g². The second power is necessary: the fundamental four sees the spin
double cover. Both the actual color trace and the actual harmonic restriction
from the protected-sector lane transform by precisely (g^2)^k. -/
noncomputable section
namespace AdS5CFT4.SUSY.Super.BPS
open scoped Matrix
open AdS5CFT4.SUSY.Scalar

def weight (i : F4) : ℂ := if i.val<2 then 1/2 else -(1/2)
def jf : FMat := Matrix.diagonal weight

theorem cartan_is_internal : charge=evenM 0 jf := by
  ext (a|a) (b|b)
  · simp [charge,diagEntry,fP,fM,Fin.sum_univ_two,evenM,Matrix.single]
  · simp [charge,diagEntry,fP,fM,Fin.sum_univ_two,evenM,Matrix.single]
  · simp [charge,diagEntry,fP,fM,Fin.sum_univ_two,evenM,Matrix.single]
  · fin_cases a <;> fin_cases b <;>
      norm_num [charge,diagEntry,fP,fM,Fin.sum_univ_two,evenM,Matrix.single,
        jf,weight,Matrix.diagonal_apply,Fin.natAdd,Fin.castAdd,Fin.ext_iff,smul_eq_mul]

def spinDiag (g : ℂ) : F4→ℂ := ![g,g,star g,star g]
def spinMatrix (g : ℂ) : FMat := Matrix.diagonal (spinDiag g)

theorem spin_member (g : ℂ) (hg : g*star g=1) : spinMatrix g ∈ Matrix.specialUnitaryGroup F4 ℂ := by
  have h1 : g*(starRingEnd ℂ) g=1 := hg
  have h2 : (starRingEnd ℂ) g*g=1 := (mul_comm _ _).trans h1
  rw [Matrix.mem_specialUnitaryGroup_iff,Matrix.mem_unitaryGroup_iff]
  constructor
  · change spinMatrix g * (spinMatrix g)ᴴ=1
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [spinMatrix,spinDiag,Matrix.diagonal_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
        Matrix.one_apply,Fin.sum_univ_four,h1,h2]
  · rw [spinMatrix,Matrix.det_diagonal,Fin.prod_univ_four]
    simp [spinDiag]
    calc
      g * g * star g * star g=(g*star g)*(g*star g) := by ring
      _ = 1 := by rw [hg,one_mul]

def spin (g : ℂ) (hg : g*star g=1) : RGroup := ⟨spinMatrix g,spin_member g hg⟩

/-- The other two complex scalar planes are fixed, not just their norms. -/
theorem rotate_scalar_plane (g : ℂ) (hg : g*star g=1) (z : Three) :
    rotateSix (spin g hg) z = ![g^2*z 0,z 1,z 2] := by
  have entry (M : FMat) (i j : F4) : (transform (spinMatrix g) M) i j=spinDiag g i*M i j*spinDiag g j := by
    simp only [transform,spinMatrix,Matrix.diagonal_transpose,Matrix.mul_diagonal,Matrix.diagonal_mul]
  have h1 : g*(starRingEnd ℂ) g=1 := hg
  change readThree (transform (spinMatrix g) (pack z))=_
  ext i; fin_cases i <;>
    simp [readThree,entry,spinDiag,pack,pow_two, mul_assoc,mul_comm,mul_left_comm,hg,h1]
  · linear_combination (z 1) * h1
  · linear_combination (z 2) * h1

theorem first_plane_cotangent (M : FMat) : (jf*M+M*jf.transpose) 0 1=M 0 1 := by
  simp [jf,weight,Matrix.diagonal_mul,Matrix.mul_diagonal]; ring

private theorem unit_components {p : ℂ} (h : p*star p=1) : p.re^2+p.im^2=1 := by
  have t:=congrArg Complex.re h
  simpa [Complex.mul_re,Complex.star_def,pow_two] using t

theorem phase_unit (g : ℂ) (hg : g*star g=1) :
    (g^2).re^2 + (g^2).im^2=1 := by
  apply unit_components
  rw [star_pow,← mul_pow,hg,one_pow]

private theorem phase_of_complex (p : ℂ) :
    AdS5CFT4.Protected.KK.Bridge.phase p.re p.im = p := by
  apply Complex.ext <;> simp [AdS5CFT4.Protected.KK.Bridge.phase,Complex.mul_re,Complex.mul_im]

open AdS5CFT4.Protected.KK
open Bridge (Color single rotateSphere)
open S5 (UnitSphere restrict highest)

/-- The same spin lift as `rotate_scalar_plane`, now acting on the two
different observable realizations independently verified by the protected lane. -/
theorem common_R_character {N : ℕ} (k : ℕ) (g : ℂ) (hg : g*star g=1)
    (A B : Color N) (x : UnitSphere) :
    let u := (g^2).re; let v := (g^2).im
    single k ((u:ℂ) • A-(v:ℂ) • B) ((v:ℂ) • A+(u:ℂ) • B) = (g^2)^k*single k A B ∧
    restrict (highest k) (rotateSphere u v (phase_unit g hg) x) = (g^2)^k*restrict (highest k) x := by
  dsimp only
  rw [Bridge.cft_charge,Bridge.sphere_charge,phase_of_complex]
  trivial

#print axioms cartan_is_internal
#print axioms rotate_scalar_plane
#print axioms common_R_character
end AdS5CFT4.SUSY.Super.BPS
