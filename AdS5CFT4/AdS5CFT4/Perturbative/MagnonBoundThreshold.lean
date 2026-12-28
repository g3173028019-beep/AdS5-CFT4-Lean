import AdS5CFT4.Perturbative.MagnonBoundNorm

/-! # Exact separated two-cluster threshold and positive breakup energy

For the one-loop bands already obtained by solving every cluster contact,
fix total translation character z. Minimize the *sum* of the two freely
separated bound-cluster energies over all divisions of the momentum.
This is not a completeness assumption about the full chain's spectral
resolution, nor a finite-coupling string decay theorem. -/
noncomputable section
namespace AdS5CFT4.Perturbative.MagnonRep.Cluster
open Real Complex
set_option linter.unusedSimpArgs false

def band (a : ℝ) (x : ℂ) : ℝ:=normSq (1-x)/a
def center (a b : ℝ) (z : ℂ) :=(b:ℂ)+(a:ℂ)*z
def breakup (a b : ℝ) (z : ℂ) :=((a+b)-‖center a b z‖)^2/(a*b*(a+b))

theorem variance {a b : ℝ} (A : 0<a) (B : 0<b) (x z : ℂ) :
    band a x+normSq (x-z)/b-band (a+b) z=
      normSq (((a+b:ℝ):ℂ)*x-center a b z)/(a*b*(a+b)):=by
  have T : a+b≠0:=by positivity
  simp only [band,center,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,
    Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,zero_add,sub_zero,add_zero]
  field_simp [A.ne',B.ne',T];ring

theorem real_bands {x y : ℂ} (X : normSq x=1) (b : ℝ) :
    normSq (x-x*y)/b=band b y:=by
  rw [show x-x*y=x*(1-y) by ring,map_mul,X,one_mul];rfl

theorem center_defect {z : ℂ} (Z : normSq z=1) (a b : ℝ) :
    (a+b)^2-normSq (center a b z)=a*b*normSq (1-z):=by
  simp only [center,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,
    Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,zero_add,sub_zero,add_zero] at Z ⊢
  linear_combination -(a^2+a*b)*Z

theorem center_le {z : ℂ} (Z : normSq z=1) {a b : ℝ} (A : 0<a) (B : 0<b) :
    ‖center a b z‖≤a+b:=by
  have E:=center_defect Z a b
  rw [Complex.normSq_eq_norm_sq] at E
  nlinarith [norm_nonneg (center a b z),mul_nonneg (mul_nonneg A.le B.le) (normSq_nonneg (1-z))]

theorem positive_breakup {z : ℂ} (Z : normSq z=1) (D : z≠1) {a b : ℝ} (A : 0<a) (B : 0<b) :
    0<breakup a b z:=by
  have E:=center_defect Z a b
  rw [Complex.normSq_eq_norm_sq] at E
  have R : 0<a*b*normSq (1-z):=mul_pos (mul_pos A B) (Complex.normSq_pos.mpr (sub_ne_zero.mpr (Ne.symm D)))
  have H : ‖center a b z‖ < a+b:=by nlinarith [norm_nonneg (center a b z)]
  unfold breakup;positivity

theorem threshold_lower {z x y : ℂ} (Z : normSq z=1) (X : normSq x=1) (XY : x*y=z)
    {a b : ℝ} (A : 0<a) (B : 0<b) :
    breakup a b z≤band a x+band b y-band (a+b) z:=by
  have U : ‖x‖=1:=by rw [Complex.normSq_eq_norm_sq] at X;nlinarith [norm_nonneg x]
  have H:=norm_sub_norm_le (((a+b:ℝ):ℂ)*x) (center a b z)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (add_pos A B),U,mul_one] at H
  have I:=variance A B x z
  rw [←XY,real_bands X] at I
  rw [XY] at I
  rw [I,breakup,Complex.normSq_eq_norm_sq]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact pow_le_pow_left₀ (sub_nonneg.2 (center_le Z A B)) H 2

def direction (w : ℂ) : ℂ:=if w=0 then 1 else w/(‖w‖:ℂ)
theorem director (w : ℂ) : normSq (direction w)=1 ∧ (‖w‖:ℂ)*direction w=w:=by
  by_cases H : w=0
  · subst w;simp [direction]
  · have N : (‖w‖:ℂ)≠0:=by exact_mod_cast (norm_ne_zero_iff.mpr H)
    refine ⟨?_,?_⟩
    · simp [direction,H,Complex.normSq_eq_norm_sq,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg w)]
    · simp [direction,H];field_simp

theorem threshold_attained {z : ℂ} (Z : normSq z=1) {a b : ℝ} (A : 0<a) (B : 0<b) :
    ∃x y : ℂ,normSq x=1 ∧ normSq y=1 ∧ x*y=z ∧
      band a x+band b y-band (a+b) z=breakup a b z:=by
  let w:=center a b z;let x:=direction w
  have ⟨X,U⟩:=director w
  have N : x≠0:=by intro H;change normSq x=1 at X;rw [H,map_zero] at X;norm_num at X
  have Y : normSq (z/x)=1:=by rw [map_div₀,Z,show normSq x=1 from X,div_one]
  have XY : x*(z/x)=z:=by field_simp
  have R : normSq (((a+b:ℝ):ℂ)*x-center a b z)=(a+b-‖w‖)^2:=by
    have F : (((a+b:ℝ):ℂ)*x-center a b z)=((a+b-‖w‖:ℝ):ℂ)*x:=by
      dsimp only [x,w] at U;rw [Complex.ofReal_sub,sub_mul];change _= _-(‖w‖:ℂ)*direction w;rw [U]
    rw [F,map_mul,show normSq x=1 from X,mul_one,Complex.normSq_ofReal];ring
  refine ⟨x,z/x,X,Y,XY,?_⟩
  have T:=variance A B x z
  rw [←XY,real_bands X] at T;rw [XY] at T
  rw [T,R];rfl

end AdS5CFT4.Perturbative.MagnonRep.Cluster
#print axioms AdS5CFT4.Perturbative.MagnonRep.Cluster.threshold_lower
#print axioms AdS5CFT4.Perturbative.MagnonRep.Cluster.threshold_attained
