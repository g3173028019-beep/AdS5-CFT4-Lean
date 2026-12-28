import AdS5CFT4.Localization.BubbleFirstScreenCuts

/-! Every one of the actual cut supports is a fixed stable ADHM
orbit: construct its compensating scalings for *all* nonzero torus
characters, not merely the generic element used in necessity. -/
open Finset
noncomputable section
namespace AdS5CFT4.Localization.BubbleFirstScreen

def scaleCut(m k:ℕ)(t c:ℂ)(i:ℕ):ℂ:=
    if i < k then c/t^(i+1) else 1/(c*t^(m-i+1))

theorem cut_fixed {m:ℕ}{d:Data}{k:ℕ}(D:cut m d k):fixed m d:=by
  rcases D with ⟨K,A,B,IH,IL,JH,JL⟩
  intro t c T C
  let g:=scaleCut m k t c
  have NZ(i:ℕ)(I:i ≤ m):g i ≠ 0:=by
    dsimp [g,scaleCut];split_ifs
    · exact div_ne_zero C (pow_ne_zero _ T)
    · exact div_ne_zero one_ne_zero (mul_ne_zero C (pow_ne_zero _ T))
  refine ⟨g,NZ,?_⟩
  constructor
  · intro i I
    by_cases H:i+1 < k
    · have J:i < k:=by omega
      dsimp [g,scaleCut]
      rw [if_pos H,if_pos J,pow_succ']
      field_simp [T,C]
    · have E:d.a i=0:=by by_contra! E;exact H ((A i I).1 E)
      simp [E]
  · intro i I
    by_cases H:k ≤ i
    · have J:¬i+1 < k:=by omega
      dsimp [g,scaleCut]
      rw [if_neg (not_lt_of_ge H),if_neg J,
        show m-i+1=(m-(i+1)+1)+1 by omega,pow_succ']
      field_simp [T,C]
    · have E:d.b i=0:=by by_contra! E;exact H ((B i I).1 E)
      simp [E]
  · by_cases H:0 < k
    · simp only [g,scaleCut,if_pos H,Nat.zero_add,pow_one]
      field_simp [T]
    · have E:d.ih=0:=by by_contra! E;exact H (IH.1 E)
      simp [E]
  · by_cases H:k ≤ m
    · simp only [g,scaleCut,if_neg (not_lt_of_ge H),Nat.sub_self,Nat.zero_add,pow_one]
      field_simp [T,C]
    · have E:d.il=0:=by by_contra! E;exact H (IL.1 E)
      simp [E]
  · simp [JH]
  · simp [JL]

theorem fixed_iff_cut(m:ℕ)(d:Data):
    stable m d∧fixed m d ↔ ∃k,cut m d k:=by
  constructor
  · rintro ⟨S,F⟩;exact necessary_cut m d S F
  · rintro ⟨k,K⟩;exact ⟨cut_stable K,cut_fixed K⟩

theorem seed_fixed(m k:ℕ)(K:k ≤ m+1):stable m (seed m k)∧fixed m (seed m k):=
  (fixed_iff_cut m _).2 ⟨k,seed_cut m k K⟩

#print axioms fixed_iff_cut
end AdS5CFT4.Localization.BubbleFirstScreen
end
