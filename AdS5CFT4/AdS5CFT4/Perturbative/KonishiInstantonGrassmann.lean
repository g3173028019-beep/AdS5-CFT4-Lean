import AdS5CFT4.Localization.BPSTBerezin
/-! # Actual sixteen-mode saturation and normalization of the Konishi pair

Physical operator input: Alday–Korchemsky arXiv:1605.06346 (2.16)–(2.17),
K^{(4)}=0 and K^{(8)}=-9·2^15 rho^6 ζ^8/(rho²+x²)^6 before multiplying
1/g². We calculate the actual top exterior coefficient for the product
of the two eight-mode polynomials using the independent zero-mode rows
and Euclidean Weyl determinant, reusing the verified BPST construction.
Equation (1.3) supplies the semiclassical collective-coordinate measure.
This is not a derivation of the quantum fluctuation determinant.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.KonishiInstanton
open AdS5CFT4.Localization.BPSTConnection
open AdS5CFT4.Localization.BPSTBerezin
open scoped BigOperators

def twoPositions (x y : X) : Fam→X
  | (.inl _,_)=>x
  | (.inr _,_)=>y

theorem actual_KK_Berezin {r : ℝ} (hr : 0<r) (a x y : X) :
    insert r a (twoPositions x y) (fun _=>1)=(n2 (y-x):ℂ)^4 := by
  rw [genuine_nonzero_shape hr a (twoPositions x y) (fun _=>y-x) (fun _ _=>rfl)]
  simp

def measureWeight (g : ℝ) : ℝ := g^8/(2^34*Real.pi^10)
def profileWeight (g : ℝ) : ℝ := -(9*2^15)/g^2

theorem actual_normalization {g : ℝ} (hg : g≠0) :
    measureWeight g*(profileWeight g)^2=81*g^4/(16*Real.pi^10) := by
  unfold measureWeight profileWeight
  field_simp [hg,Real.pi_ne_zero] <;> ring

#print axioms actual_KK_Berezin
#print axioms actual_normalization
end AdS5CFT4.Perturbative.KonishiInstanton
