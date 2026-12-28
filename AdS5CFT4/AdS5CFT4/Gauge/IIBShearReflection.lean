import AdS5CFT4.Gauge.IIBShearGeometry
/-! # Tensorial reflection for arbitrary (not necessarily diagonal) curvature
At stationary linear shear the time-gradient curvature contains
off-diagonal components. The quartic contractions are invariant under
reflection of the time frame, *before* taking any field derivatives. -/
noncomputable section
namespace AdS5CFT4.Gauge.IIBShear
open Finset AdS5CFT4.Localization BlackStringCartan BlackR4Contraction
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
def refl (s:ι→ℝ) (C:Tensor ι ℝ):Tensor ι ℝ:=fun a b c d=>s a*s b*s c*s d*C a b c d
theorem sub_reflectA (s:ι→ℝ) (h:∀i,s i^2=1) (C:Tensor ι ℝ) (a b p q:ι):
    A (refl s C) a b p q=s a*s b*s p*s q*A C a b p q:=by
  unfold A refl;simp only [mul_sum]
  apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _
  calc _=(s i^2*s j^2)*(s a*s b*s p*s q*(C a i j b*C p i j q)):=by ring
       _=_:=by simp [h]
theorem sub_reflectB (s:ι→ℝ) (h:∀i,s i^2=1) (C:Tensor ι ℝ) (a b p q:ι):
    B (refl s C) a b p q=s a*s b*s p*s q*B C a b p q:=by
  unfold B refl;simp only [mul_sum]
  apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _
  calc _=(s i^2*s j^2)*(s a*s b*s p*s q*(C a b i j*C p q i j)):=by ring
       _=_:=by simp [h]
theorem quartic_reflection (s:ι→ℝ) (h:∀i,s i^2=1) (C:Tensor ι ℝ):twiceW (refl s C)=twiceW C:=by
  have aux (A B:Tensor ι ℝ) (a b p q:ι):(s a*s b*s p*s q*A a b p q)*(s a*s p*s q*s b*B a p q b)=A a b p q*B a p q b:=by
    calc _=(s a^2*s b^2*s p^2*s q^2)*(A a b p q*B a p q b):=by ring
         _=_:=by simp [h]
  unfold twiceW first second;simp_rw [sub_reflectA s h,sub_reflectB s h,aux]
def Ric4 (C:Tensor ι ℝ) (i j:ι):=∑a,C i a j a
def scalar4 (C:Tensor ι ℝ):=∑i,Ric4 C i i
def sch4 (d:ℝ) (C:Tensor ι ℝ) (a b:ι):=(Ric4 C a b-(if a=b then scalar4 C/(2*(d-1)) else 0))/(d-2)
def Weyl4 (d:ℝ) (C:Tensor ι ℝ) (a b c e:ι):= C a b c e-
  ((if a=c then sch4 d C b e else 0)-(if a=e then sch4 d C b c else 0)-
   (if b=c then sch4 d C a e else 0)+(if b=e then sch4 d C a c else 0))
theorem Ric4_refl (s:ι→ℝ) (h:∀i,s i^2=1) (C:Tensor ι ℝ) (a b:ι):Ric4 (refl s C) a b=s a*s b*Ric4 C a b:=by
  unfold Ric4 refl;rw [mul_sum];apply sum_congr rfl;intro i _
  calc _=s i^2*(s a*s b*C a i b i):=by ring
       _=_:=by simp [h]
theorem scalar4_refl (s:ι→ℝ) (h:∀i,s i^2=1) (C:Tensor ι ℝ):scalar4 (refl s C)=scalar4 C:=by
  unfold scalar4;simp_rw [Ric4_refl s h,←sq,h,one_mul]
theorem sch4_refl (s:ι→ℝ) (h:∀i,s i^2=1) (d:ℝ) (C:Tensor ι ℝ) (a b:ι):sch4 d (refl s C) a b=s a*s b*sch4 d C a b:=by
  unfold sch4;rw [scalar4_refl s h,Ric4_refl s h]
  by_cases e:a=b
  · subst b;rw [←sq,h];simp
  · simp [e];ring
theorem weyl4_refl (s:ι→ℝ) (h:∀i,s i^2=1) (d:ℝ) (C:Tensor ι ℝ):Weyl4 d (refl s C)=refl s (Weyl4 d C):=by
  funext a b c e;change Weyl4 d (refl s C) a b c e=s a*s b*s c*s e*(Weyl4 d C a b c e); unfold Weyl4;simp_rw [sch4_refl s h]; unfold refl
  have h4 (i):s i^4=1:=by calc s i^4=(s i^2)^2:=by ring
                                _=1:=by rw [h];norm_num
  repeat' split_ifs at * <;> subst_vars
  all_goals ring_nf <;> simp only [h,h4,one_mul,mul_one] <;>ring
#print axioms quartic_reflection
#print axioms weyl4_refl
end AdS5CFT4.Gauge.IIBShear
