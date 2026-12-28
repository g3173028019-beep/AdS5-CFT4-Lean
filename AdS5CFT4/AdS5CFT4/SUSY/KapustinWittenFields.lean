import AdS5CFT4.SUSY.KapustinWittenForms
import AdS5CFT4.Gauge.SmoothSpacetime

/-! The GL-twisted SYM equations in a genuine Euclidean R⁴ chart.
The four adjoint components φ are the twisted four scalar directions
assembled into a one-form; their indexing is spacetime after the twist.
Gauge.SmoothSpacetime supplies honest partial differentiation of smooth
matrix-valued fields. We take A,φ in the anti-Hermitian convention,
D=∂+[A,·]. The vanishing of the twisted fermion variations is the
external input of KW Eq.(3.29), with σ=0, e.g. the irreducible branch;
it is not a proof of the interacting quantum localization measure. -/
noncomputable section
open scoped Matrix BigOperators
namespace AdS5CFT4.SUSY.KapustinWitten
open AdS5CFT4.Gauge
variable {N:ℕ}
abbrev M (N:ℕ):=Colour N Smooth
abbrev One (N:ℕ):=Connection N Smooth

def realCurv (A Φ:One N)(i j:Ix):M N:=
 curv continuum A i j-bracket (Φ i) (Φ j)
def mixedCurv (A Φ:One N)(i j:Ix):M N:=
 cov continuum A i (Φ j)-cov continuum A j (Φ i)
def moment (A Φ:One N):M N:= -(∑ i:Ix,cov continuum A i (Φ i))
def conn (c:ℂ)(A Φ:One N):One N:=fun i=> A i+c • Φ i
def equation (t:ℂ)(A Φ:One N):Prop:=
 KW t (slots (realCurv A Φ)) (slots (mixedCurv A Φ)) ∧ moment A Φ=0

lemma entry_complex_constant (c:ℂ)(i:Ix)(X:M N):
 entryD continuum i (c • X)=c • entryD continuum i X:=by
 change entryD continuum i ((algebraMap ℂ Smooth c) • X)=
    (algebraMap ℂ Smooth c) • entryD continuum i X
 exact slotD_smul_const continuum _ (d_constant c) (.inl i) X

theorem shifted_curvature (c:ℂ)(A Φ:One N)(i j:Ix):
 curv continuum (conn c A Φ) i j=
 curv continuum A i j+c • mixedCurv A Φ i j+(c*c) • bracket (Φ i) (Φ j):=by
 simp only [conn,curv,mixedCurv,cov,bracket,map_add,entry_complex_constant,
  Matrix.smul_mul,Matrix.mul_smul,add_mul,mul_add,smul_sub,smul_add,smul_smul]
 abel

theorem complex_curvature (A Φ:One N)(i j:Ix):
 curv continuum (conn Complex.I A Φ) i j=
 realCurv A Φ i j+Complex.I • mixedCurv A Φ i j:=by
 rw [shifted_curvature,Complex.I_mul_I]
 unfold realCurv
 module

theorem complexified_flat (A Φ:One N):
 equation Complex.I A Φ ↔
 (∀i j,curv continuum (conn Complex.I A Φ) i j=0) ∧ moment A Φ=0:=by
 unfold equation
 rw [complex_branch]
 have eqn : slots (curv continuum (conn Complex.I A Φ))=
     slots (realCurv A Φ)+Complex.I • slots (mixedCurv A Φ):=by
  funext k; exact complex_curvature A Φ (row k) (col k)
 rw [←eqn,slots_faithful _ (curv_skew continuum (conn Complex.I A Φ)) (curv_self continuum (conn Complex.I A Φ))]

def compact (A:One N):Prop:=∀i,(A i)ᴴ= -A i
lemma skew_bracket (X Y:M N)(hX:Xᴴ= -X)(hY:Yᴴ= -Y):
 (bracket X Y)ᴴ= -(bracket X Y):=by
 simp [bracket,Matrix.conjTranspose_sub,Matrix.conjTranspose_mul,hX,hY,sub_eq_add_neg,add_comm]
lemma skew_derivative (i:Ix)(X:M N)(hX:Xᴴ= -X):
 (entryD continuum i X)ᴴ= -entryD continuum i X:=by
 rw [←d_dagger,hX,map_neg]
lemma skew_F (A:One N)(h:compact A)(i j:Ix):
 (curv continuum A i j)ᴴ= -curv continuum A i j:=by
 unfold curv
 rw [Matrix.conjTranspose_add,Matrix.conjTranspose_sub,skew_derivative _ _ (h j),
   skew_derivative _ _ (h i),skew_bracket _ _ (h i) (h j)]
 abel
lemma skew_D (A:One N)(h:compact A)(i:Ix)(X:M N)(hx:Xᴴ= -X):
 (cov continuum A i X)ᴴ= -cov continuum A i X:=by
 unfold cov
 rw [Matrix.conjTranspose_add,skew_derivative _ _ hx,skew_bracket _ _ (h i) hx]
 abel
lemma real_skew (A Φ:One N)(hA:compact A)(hΦ:compact Φ)(i j:Ix):
 (realCurv A Φ i j)ᴴ= -realCurv A Φ i j:=by
 unfold realCurv
 rw [Matrix.conjTranspose_sub,skew_F A hA,
  skew_bracket _ _ (hΦ i) (hΦ j)]
 abel
lemma mixed_skew (A Φ:One N)(hA:compact A)(hΦ:compact Φ)(i j:Ix):
 (mixedCurv A Φ i j)ᴴ= -mixedCurv A Φ i j:=by
 unfold mixedCurv
 rw [Matrix.conjTranspose_sub,skew_D A hA _ _ (hΦ j),skew_D A hA _ _ (hΦ i)]
 abel

lemma flat_real_parts (X Y:M N)(hx:Xᴴ= -X)(hy:Yᴴ= -Y)
 (h:X+Complex.I • Y=0):X=0 ∧ Y=0:=by
 have hc:=congrArg Matrix.conjTranspose h
 have Hs:star Complex.I= -Complex.I:=Complex.conj_I
 simp only [Matrix.conjTranspose_add,Matrix.conjTranspose_smul,hx,hy,
  Hs,smul_neg,neg_smul,neg_neg,Matrix.conjTranspose_zero] at hc
 have hh:(2:ℂ) • X=0:=by
  calc _=(X+Complex.I • Y)-(-X+Complex.I • Y):=by module
       _=0:=by rw [h,hc,sub_zero]
 have hz:X=0:=(smul_eq_zero.mp hh).resolve_left (by norm_num)
 rw [hz,zero_add] at h
 exact ⟨hz,(smul_eq_zero.mp h).resolve_left Complex.I_ne_zero⟩

theorem complexified_real_system (A Φ:One N)(hA:compact A)(hΦ:compact Φ):
 equation Complex.I A Φ ↔
 (∀i j,realCurv A Φ i j=0 ∧ mixedCurv A Φ i j=0) ∧ moment A Φ=0:=by
 rw [complexified_flat]
 constructor
 · rintro ⟨H,m⟩
   refine ⟨fun i j=>flat_real_parts _ _ (real_skew A Φ hA hΦ i j)
      (mixed_skew A Φ hA hΦ i j) ?_,m⟩
   rw [←complex_curvature];exact H i j
 · rintro ⟨H,m⟩
   refine ⟨fun i j=>?_,m⟩
   rw [complex_curvature,(H i j).1,(H i j).2,smul_zero,add_zero]
#print axioms shifted_curvature
#print axioms complexified_flat
#print axioms complexified_real_system
end AdS5CFT4.SUSY.KapustinWitten
