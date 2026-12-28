import AdS5CFT4.Localization.CurvatureContourResidue
/-! Finite Laurent coefficient mathematics for the independently
provided author notebook NearBPSWeakCoupling.nb (1510.02098v1).
The rational monomial data keep the kernel-certified coefficient
calculation separate from any numerical fit or Γ normalization. -/
noncomputable section
open Complex Real Set Filter MeasureTheory
open scoped Topology
namespace AdS5CFT4.Localization.CurvatureNotebook
open AdS5CFT4.Localization.CurvatureContour
open AdS5CFT4.Localization.CuspLaurent

structure Mon where
  a:ℚ
  ph:ℕ
  pi2:ℕ
  x:ℤ
  y:ℤ
  deriving DecidableEq, Repr
abbrev Poly:=List Mon

def times (m n:Mon):Mon:=⟨m.a*n.a,m.ph+n.ph,m.pi2+n.pi2,m.x+n.x,m.y+n.y⟩
def mul (a b:Poly):Poly:=a.flatMap (fun m=>b.map (times m))
def add(a b:Poly):Poly:=a++b
def smul(a:ℚ)(b:Poly):Poly:=b.map (fun m=>{m with a:=a*m.a})
def one:Poly:=[⟨1,0,0,0,0⟩]
def mono(a:ℚ)(ph pi2:ℕ)(x y:ℤ):Poly:=[⟨a,ph,pi2,x,y⟩]
def moment (a:Poly):Poly:=a.filter (fun m=>m.x=0 && m.y=0)

def monEval (f P:ℂ)(p:ℝ×ℝ)(m:Mon):ℂ:=(m.a:ℂ)*f^m.ph*P^m.pi2*char m.x p.1*char m.y p.2
def eval (f P:ℂ)(p:ℝ×ℝ)(a:Poly):ℂ:=(a.map (monEval f P p)).sum

lemma eval_mono (f P:ℂ)(p:ℝ×ℝ)(a:ℚ)(ph pi2:ℕ)(x y:ℤ):
    eval f P p (mono a ph pi2 x y)=(a:ℂ)*f^ph*P^pi2*char x p.1*char y p.2:=by
  simp [eval,mono,monEval]
lemma eval_add(f P:ℂ)(p:ℝ×ℝ)(a b:Poly):eval f P p (add a b)=eval f P p a+eval f P p b:=by
  simp [eval,add,List.sum_append]
lemma eval_times(f P:ℂ)(p:ℝ×ℝ)(m n:Mon):
    monEval f P p (times m n)=monEval f P p m*monEval f P p n:=by
  simp only [monEval,times,Rat.cast_mul,pow_add,char_add]
  ring
lemma eval_smul(f P:ℂ)(p:ℝ×ℝ)(a:ℚ)(b:Poly):eval f P p (smul a b)=(a:ℂ)*eval f P p b:=by
  induction b with
  | nil=>simp [eval,smul]
  | cons m b ih=>
    change monEval f P p {m with a:=a*m.a}+eval f P p (smul a b)=
      (a:ℂ)*(monEval f P p m+eval f P p b)
    rw [ih]
    simp only [monEval,Rat.cast_mul]
    ring
lemma eval_times_map(f P:ℂ)(p:ℝ×ℝ)(m:Mon)(b:Poly):
    eval f P p (b.map (times m))=monEval f P p m*eval f P p b:=by
  induction b with
  | nil=>simp [eval]
  | cons n b ih=>
    change monEval f P p (times m n)+eval f P p (b.map (times m))=
      monEval f P p m*(monEval f P p n+eval f P p b)
    rw [eval_times,ih,mul_add]
lemma eval_mul(f P:ℂ)(p:ℝ×ℝ)(a b:Poly):eval f P p (mul a b)=eval f P p a*eval f P p b:=by
  induction a with
  | nil=>simp [eval,mul]
  | cons m a ih=>
    change eval f P p (add (b.map (times m)) (mul a b))=
      (monEval f P p m+eval f P p a)*eval f P p b
    rw [eval_add,eval_times_map,ih,add_mul]

lemma mon_cont(f P:ℂ)(m:Mon):Continuous (fun p:ℝ×ℝ=>monEval f P p m):=by
  unfold monEval
  exact (continuous_const.mul ((char_cont m.x).comp continuous_fst)).mul
    ((char_cont m.y).comp continuous_snd)
lemma eval_cont(f P:ℂ)(a:Poly):Continuous (fun p:ℝ×ℝ=>eval f P p a):=by
  induction a with
  | nil=>exact continuous_const
  | cons m a ih=>exact (mon_cont f P m).add ih

lemma mon_integrable(f P:ℂ)(m:Mon):Integrable (fun p:ℝ×ℝ=>monEval f P p m) circle2:=by
  unfold monEval circle2
  have A:=circle_int (char m.x) (char_cont _)
  have B:=circle_int (char m.y) (char_cont _)
  exact ((A.const_mul ((m.a:ℂ)*f^m.ph*P^m.pi2)).smul_prod B)

lemma mon_integral(f P:ℂ)(m:Mon):
    (∫p,monEval f P p m ∂circle2)=
      if m.x=0 ∧ m.y=0 then (m.a:ℂ)*f^m.ph*P^m.pi2 else 0:=by
  unfold monEval circle2
  rw [integral_prod_mul (fun t=>(m.a:ℂ)*f^m.ph*P^m.pi2*char m.x t) (char m.y),integral_const_mul,int_char,int_char]
  split_ifs <;> simp_all

lemma eval_integrable(f P:ℂ)(a:Poly):Integrable (fun p:ℝ×ℝ=>eval f P p a) circle2:=by
  induction a with
  | nil=>exact integrable_zero _ _ _
  | cons m a ih=>exact (mon_integrable f P m).add ih

theorem actual_constant_coefficient (f P:ℂ)(a:Poly):
    (∫p,eval f P p a ∂circle2)=eval f P (0,0) (moment a):=by
  induction a with
  | nil=>simp [eval,moment]
  | cons m a ih=>
    change (∫p,(monEval f P p m+eval f P p a) ∂circle2)=_
    rw [integral_add (mon_integrable f P m) (eval_integrable f P a),mon_integral,ih]
    by_cases H:m.x=0 ∧ m.y=0
    · rw [if_pos H]
      obtain ⟨Hx,Hy⟩:=H
      have E:moment (m::a)=m::moment a:=by simp [moment,Hx,Hy]
      rw [E]
      change (m.a:ℂ)*f^m.ph*P^m.pi2+eval f P (0,0) (moment a)=
        monEval f P (0,0) m+eval f P (0,0) (moment a)
      simp [monEval,Hx,Hy,char_zero]
    · rw [if_neg H,zero_add]
      have E:moment (m::a)=moment a:=by simp [moment,H]
      rw [E]
#print axioms actual_constant_coefficient
end AdS5CFT4.Localization.CurvatureNotebook
