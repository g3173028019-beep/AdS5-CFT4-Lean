import AdS5CFT4.Gauge.STUHelicalBFOriginal
/-! Even if one permits complex masses in the original pencil,
the canonical spectral parameter is real. A k-dependent symmetric
mass form is obtained by the exact metric-row combination Y=z+e⋅f;
for k=0 the nonzero rank-one eigenvalue is 2 and remaining roots 0.
This reality certificate is independent of the BF determinant. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUHelicalBF
open Complex Matrix
open scoped BigOperators
def ZVec:=Fin 3→ℂ
def dotZ(e:Vec)(x:ZVec):ℂ:=∑i:Fin 3,(e i:ℂ)*x i
def topZ(e:Vec)(x:ZVec)(ell:ℂ)(k:ℝ)(z:ℂ)(i:Fin 3):ℂ:=
  (ell-(k:ℂ)^2)*x i-(k:ℂ)*∑j:Fin 3,(S e i j:ℂ)*x j+(e i:ℂ)*z
def bottomZ(e:Vec)(x:ZVec)(ell:ℂ)(k:ℝ)(z:ℂ):ℂ:=
  ell*dotZ e x+(ell-(k:ℂ)^2)*z
def yZ(e:Vec)(x:ZVec)(z:ℂ):ℂ:=z+dotZ e x
def symTop(e:Vec)(x:ZVec)(ell:ℂ)(k:ℝ)(y:ℂ)(i:Fin 3):ℂ:=
  ell*x i-(k:ℂ)^2*x i-(k:ℂ)*∑j:Fin 3,(S e i j:ℂ)*x j-
    (e i:ℂ)*dotZ e x+(e i:ℂ)*y
def symBottom(e:Vec)(x:ZVec)(ell:ℂ)(k:ℝ)(y:ℂ):ℂ:=
  ell*y-(k:ℂ)^2*(y-dotZ e x)

theorem sym_top_exact(e:Vec)(x:ZVec)(ell:ℂ)(k:ℝ)(z:ℂ)(i:Fin 3):
    symTop e x ell k (yZ e x z) i=topZ e x ell k z i:=by
  unfold symTop yZ topZ;ring
theorem sym_bottom_exact(e:Vec)(x:ZVec)(ell:ℂ)(k:ℝ)(z:ℂ):
    symBottom e x ell k (yZ e x z)=bottomZ e x ell k z:=by
  unfold symBottom yZ bottomZ;ring

def weightedNorm(x:ZVec)(k:ℝ)(y:ℂ):ℝ:=
  k^2*(Complex.normSq (x 0)+Complex.normSq (x 1)+Complex.normSq (x 2))+Complex.normSq y

theorem imaginary_work(e:Vec)(x:ZVec)(ell:ℂ)(k:ℝ)(y:ℂ):
    ( (k:ℂ)^2*((star (x 0))*symTop e x ell k y 0+
        (star (x 1))*symTop e x ell k y 1+
        (star (x 2))*symTop e x ell k y 2)+
        (star y)*symBottom e x ell k y).im=ell.im*weightedNorm x k y:=by
  norm_num [symTop,symBottom,dotZ,Fin.sum_univ_three,S,weightedNorm,
    Complex.normSq_apply,Complex.mul_im,Complex.mul_re,Complex.add_im,Complex.add_re,
    Complex.sub_im,Complex.sub_re,pow_two,Complex.star_def] <;>ring

theorem zero_k_no_complex(e:Vec)(x:ZVec)(ell z:ℂ)(en:AdS5CFT4.Gauge.STUHelicalBF.normSq e=2)
    (T:∀i,topZ e x ell 0 z i=0)(B:bottomZ e x ell 0 z=0)
    (N:x≠(fun _=>0)∨z≠0):ell=0∨ell=2:=by
  by_cases E:ell=0
  · exact Or.inl E
  right
  have Y:yZ e x z=0:=by
    have H:ell*yZ e x z=0:=by simpa [symBottom] using (sym_bottom_exact e x ell 0 z).trans B
    exact (mul_eq_zero.mp H).resolve_left E
  have T0:∀i,ell*x i=(e i:ℂ)*dotZ e x:=by
    intro i
    have G: symTop e x ell 0 (yZ e x z) i=0:=(sym_top_exact e x ell 0 z i).trans (T i)
    rw [Y] at G
    simpa [symTop,sub_eq_zero] using G
  have H:ell*dotZ e x=2*dotZ e x:=by
    have A:((e 0:ℂ)^2+(e 1:ℂ)^2+(e 2:ℂ)^2)=2:=by exact_mod_cast en
    unfold dotZ at T0 ⊢
    simp only [Fin.sum_univ_three] at T0 ⊢
    linear_combination (e 0:ℂ)*T0 0+(e 1:ℂ)*T0 1+(e 2:ℂ)*T0 2+
      ((e 0:ℂ)*x 0+(e 1:ℂ)*x 1+(e 2:ℂ)*x 2)*A
  have dotn:dotZ e x≠0:=by
    intro dot0
    have X:x=(fun _=>0):=by
      funext i
      have A:=T0 i
      rw [dot0,mul_zero] at A
      exact (mul_eq_zero.mp A).resolve_left E
    have Z:z=0:=by
      unfold yZ at Y;rw [dot0,add_zero] at Y;exact Y
    rcases N with N|N
    · exact N X
    · exact N Z
  exact (mul_right_cancel₀ dotn H)

theorem canonical_mass_real(e:Vec)(x:ZVec)(ell z:ℂ)(k:ℝ)
    (en:AdS5CFT4.Gauge.STUHelicalBF.normSq e=2)
    (T:∀i,topZ e x ell k z i=0)(B:bottomZ e x ell k z=0)
    (N:x≠(fun _=>0)∨z≠0):ell.im=0:=by
  by_cases K:k=0
  · subst k
    rcases zero_k_no_complex e x ell z en T B N with E|E <;>rw [E] <;>norm_num
  let y:=yZ e x z
  have H(i:Fin 3):symTop e x ell k y i=0:=(sym_top_exact e x ell k z i).trans (T i)
  have J:symBottom e x ell k y=0:=(sym_bottom_exact e x ell k z).trans B
  have W:=imaginary_work e x ell k y
  simp only [H,J,mul_zero,add_zero,Complex.zero_im] at W
  have P:0<weightedNorm x k y:=by
    unfold weightedNorm
    by_cases X:x=(fun _=>0)
    · have Z:z≠0:=N.resolve_left (fun h=>h X)
      have Y:y=z:=by unfold y yZ dotZ;rw [X];simp
      rw [Y,X]
      simp [Complex.normSq_pos.mpr Z]
    · have P:0<Complex.normSq (x 0)+Complex.normSq (x 1)+Complex.normSq (x 2):=by
        by_contra E
        have A0:Complex.normSq (x 0)=0:=by linarith [Complex.normSq_nonneg (x 0),Complex.normSq_nonneg (x 1),Complex.normSq_nonneg (x 2)]
        have A1:Complex.normSq (x 1)=0:=by linarith [Complex.normSq_nonneg (x 0),Complex.normSq_nonneg (x 1),Complex.normSq_nonneg (x 2)]
        have A2:Complex.normSq (x 2)=0:=by linarith [Complex.normSq_nonneg (x 0),Complex.normSq_nonneg (x 1),Complex.normSq_nonneg (x 2)]
        apply X;funext i;fin_cases i
        · exact Complex.normSq_eq_zero.mp A0
        · exact Complex.normSq_eq_zero.mp A1
        · exact Complex.normSq_eq_zero.mp A2
      exact add_pos_of_pos_of_nonneg (mul_pos (sq_pos_of_ne_zero K) P) (Complex.normSq_nonneg y)
  exact (mul_eq_zero.mp W.symm).resolve_right P.ne'

#print axioms imaginary_work
#print axioms zero_k_no_complex
#print axioms canonical_mass_real
end AdS5CFT4.Gauge.STUHelicalBF
