import AdS5CFT4.Localization.BubbleFirstScreenCharacter

/-! Literal graded ADHM invariance for the first-screen chain.
V has one weight at m,m−2,…,−m; the two framing weights are
m and −m. The actual matrix commutator equations force exactly
neighboring arrows and endpoint framings for m>0. -/
open Matrix Finset Complex
noncomputable section
namespace AdS5CFT4.Localization.BubbleFirstScreen

abbrev V(m:ℕ):=Fin (m+1)
abbrev W:=Fin 2
def k(m:ℕ)(i:V m):ℂ:=(m:ℂ)-2*(i.val:ℂ)
def w(m:ℕ)(a:W):ℂ:=if a=0 then (m:ℂ) else -(m:ℂ)
def K(m:ℕ):Matrix (V m) (V m) ℂ:=Matrix.diagonal (k m)
def M(m:ℕ):Matrix W W ℂ:=Matrix.diagonal (w m)

def invariant {m:ℕ}(A B:Matrix (V m) (V m) ℂ)(I:Matrix (V m) W ℂ)(J:Matrix W (V m) ℂ):Prop:=
    (2:ℂ) • A+(K m*A-A*K m)=0 ∧
    (-2:ℂ) • B+(K m*B-B*K m)=0 ∧ K m*I-I*M m=0 ∧ M m*J-J*K m=0

def endpoint(m:ℕ)(a:W):ℕ:=if a=0 then 0 else m
def shape {m:ℕ}(A B:Matrix (V m) (V m) ℂ)(I:Matrix (V m) W ℂ)(J:Matrix W (V m) ℂ):Prop:=
    (∀i j,i.val≠j.val+1→A i j=0) ∧
    (∀i j,j.val≠i.val+1→B i j=0) ∧
    (∀i a,i.val≠endpoint m a→I i a=0) ∧
    (∀a i,i.val≠endpoint m a→J a i=0)

theorem invariant_scalar {m:ℕ}(A B:Matrix (V m) (V m) ℂ)(I:Matrix (V m) W ℂ)(J:Matrix W (V m) ℂ):
    invariant A B I J ↔
    (∀i j,(2+k m i-k m j)*A i j=0) ∧
    (∀i j,(-2+k m i-k m j)*B i j=0) ∧
    (∀i a,(k m i-w m a)*I i a=0) ∧
    (∀a i,(w m a-k m i)*J a i=0):=by
  unfold invariant
  constructor
  · rintro ⟨HA,HB,HI,HJ⟩
    refine ⟨?_,?_,?_,?_⟩
    · intro i j
      have E:=congrFun (congrFun HA i) j
      simp only [K,diagonal_mul,mul_diagonal,Pi.add_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.zero_apply] at E
      linear_combination E
    · intro i j
      have E:=congrFun (congrFun HB i) j
      simp only [K,diagonal_mul,mul_diagonal,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.zero_apply] at E
      linear_combination E
    · intro i a
      have E:=congrFun (congrFun HI i) a
      simp only [K,M,diagonal_mul,mul_diagonal,Matrix.sub_apply,Matrix.zero_apply] at E
      linear_combination E
    · intro a i
      have E:=congrFun (congrFun HJ a) i
      simp only [K,M,diagonal_mul,mul_diagonal,Matrix.sub_apply,Matrix.zero_apply] at E
      linear_combination E
  · rintro ⟨HA,HB,HI,HJ⟩
    refine ⟨?_,?_,?_,?_⟩
    · ext i j
      simp only [K,diagonal_mul,mul_diagonal,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.zero_apply]
      linear_combination HA i j
    · ext i j
      simp only [K,diagonal_mul,mul_diagonal,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.zero_apply]
      linear_combination HB i j
    · ext i a
      simp only [K,M,diagonal_mul,mul_diagonal,Matrix.sub_apply,Matrix.zero_apply]
      linear_combination HI i a
    · ext a i
      simp only [K,M,diagonal_mul,mul_diagonal,Matrix.sub_apply,Matrix.zero_apply]
      linear_combination HJ a i

theorem plus_weight(m:ℕ)(i j:V m):2+k m i-k m j=0↔i.val=j.val+1:=by
  unfold k
  constructor
  · intro H
    have E:((i.val:ℂ))=(j.val:ℂ)+1:=by linear_combination -H/2
    exact_mod_cast E
  · intro H
    have E:((i.val:ℂ))=(j.val:ℂ)+1:=by exact_mod_cast H
    rw [E];ring

theorem minus_weight(m:ℕ)(i j:V m):-2+k m i-k m j=0↔j.val=i.val+1:=by
  unfold k
  constructor
  · intro H
    have E:((j.val:ℂ))=(i.val:ℂ)+1:=by linear_combination H/2
    exact_mod_cast E
  · intro H
    have E:((j.val:ℂ))=(i.val:ℂ)+1:=by exact_mod_cast H
    rw [E];ring

theorem frame_weight(m:ℕ)(i:V m)(a:W):k m i-w m a=0↔i.val=endpoint m a:=by
  fin_cases a
  · simp [k,w,endpoint]
  · simp [k,w,endpoint]
    constructor
    · intro H
      have E:(i.val:ℂ)=(m:ℂ):=by linear_combination -H/2
      exact_mod_cast E
    · intro H
      have E:(i.val:ℂ)=(m:ℂ):=by exact_mod_cast H
      rw [E];ring

theorem actual_shape {m:ℕ}(A B:Matrix (V m) (V m) ℂ)(I:Matrix (V m) W ℂ)(J:Matrix W (V m) ℂ):
    invariant A B I J↔shape A B I J:=by
  rw [invariant_scalar]
  unfold shape
  constructor
  · rintro ⟨HA,HB,HI,HJ⟩
    refine ⟨?_,?_,?_,?_⟩
    · intro i j H
      exact (mul_eq_zero.mp (HA i j)).resolve_left (fun E=>H ((plus_weight m i j).1 E))
    · intro i j H
      exact (mul_eq_zero.mp (HB i j)).resolve_left (fun E=>H ((minus_weight m i j).1 E))
    · intro i a H
      exact (mul_eq_zero.mp (HI i a)).resolve_left (fun E=>H ((frame_weight m i a).1 E))
    · intro a i H
      exact (mul_eq_zero.mp (HJ a i)).resolve_left (fun E=>H ((frame_weight m i a).1 (by linear_combination -E)))
  · rintro ⟨HA,HB,HI,HJ⟩
    refine ⟨?_,?_,?_,?_⟩
    · intro i j
      by_cases H:i.val=j.val+1
      · rw [(plus_weight m i j).2 H,zero_mul]
      · rw [HA i j H,mul_zero]
    · intro i j
      by_cases H:j.val=i.val+1
      · rw [(minus_weight m i j).2 H,zero_mul]
      · rw [HB i j H,mul_zero]
    · intro i a
      by_cases H:i.val=endpoint m a
      · rw [(frame_weight m i a).2 H,zero_mul]
      · rw [HI i a H,mul_zero]
    · intro a i
      by_cases H:i.val=endpoint m a
      · have E:= (frame_weight m i a).2 H
        have E':w m a-k m i=0:=by linear_combination -E
        rw [E',zero_mul]
      · rw [HJ a i H,mul_zero]

theorem no_reverse_flat {m:ℕ}(A B:Matrix (V m) (V m) ℂ)(I:Matrix (V m) W ℂ)(J:Matrix W (V m) ℂ)
    (H:shape A B I J)(Z:J=0)(NR:∀i j,A i j=0∨B j i=0):
    A*B-B*A+I*J=0:=by
  rcases H with ⟨HA,HB,HI,HJ⟩
  have E: A*B=0:=by
    ext i j
    rw [Matrix.mul_apply,Matrix.zero_apply]
    apply sum_eq_zero;intro l _
    by_cases U:i=j
    · subst j;rcases NR i l with H|H
      · rw [H,zero_mul]
      · rw [H,mul_zero]
    · by_cases U1:i.val=l.val+1
      · have V1:j.val≠l.val+1:=by intro T;apply U;apply Fin.val_injective;omega
        rw [HB l j V1,mul_zero]
      · rw [HA i l U1,zero_mul]
  have F:B*A=0:=by
    ext i j
    rw [Matrix.mul_apply,Matrix.zero_apply]
    apply sum_eq_zero;intro l _
    by_cases U:i=j
    · subst j
      rcases NR l i with H|H
      · rw [H,mul_zero]
      · rw [H,zero_mul]
    · by_cases U1:l.val=i.val+1
      · have V1:l.val≠j.val+1:=by intro T;apply U;apply Fin.val_injective;omega
        rw [HA l j V1,mul_zero]
      · rw [HB i l U1,zero_mul]
  rw [E,F,Z,Matrix.mul_zero,sub_self,add_zero]

#print axioms actual_shape
#print axioms no_reverse_flat
end AdS5CFT4.Localization.BubbleFirstScreen
end
