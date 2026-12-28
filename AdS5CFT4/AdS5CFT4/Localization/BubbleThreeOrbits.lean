import AdS5CFT4.Localization.BubbleThreeFixed
/-! The three support cases are exactly three different complex
gauge orbits with normalized representatives; the multiplicative
compensation equations are equivalent to the literal action. -/
noncomputable section
namespace AdS5CFT4.Localization.BubbleThree
@[ext] theorem data_ext {d e:Data}(A:d.a=e.a)(B:d.b=e.b)(IH:d.ih=e.ih)(IL:d.il=e.il)
    (JH:d.jh=e.jh)(JL:d.jl=e.jl):d=e:=by
  cases d;cases e;simp_all
def act(t c gH gL:ℂ)(d:Data):Data:=
  ⟨t*gL*d.a/gH,t*gH*d.b/gL,t*gH*d.ih/c,t*c*gL*d.il,
    t*c*d.jh/gH,t*d.jl/(c*gL)⟩
theorem compensated_action(d:Data)(t c gH gL:ℂ)(C:c≠0)(H:gH≠0)(L:gL≠0):
    Compensated d t c gH gL↔act t c gH gL d=d:=by
  constructor
  · intro P
    apply data_ext
    · exact (div_eq_iff H).2 (by linear_combination P.A)
    · exact (div_eq_iff L).2 (by linear_combination P.B)
    · exact (div_eq_iff C).2 (by linear_combination P.IH)
    · exact P.IL
    · exact (div_eq_iff H).2 (by linear_combination P.JH)
    · exact (div_eq_iff (mul_ne_zero C L)).2 (by linear_combination P.JL)
  · intro P
    constructor
    · have E:=congrArg Data.a P
      change t*gL*d.a/gH=d.a at E
      have Q:=(div_eq_iff H).1 E
      linear_combination Q
    · have E:=congrArg Data.b P
      change t*gH*d.b/gL=d.b at E
      have Q:=(div_eq_iff L).1 E
      linear_combination Q
    · have E:=congrArg Data.ih P
      change t*gH*d.ih/c=d.ih at E
      have Q:=(div_eq_iff C).1 E
      linear_combination Q
    · exact congrArg Data.il P
    · have E:=congrArg Data.jh P
      change t*c*d.jh/gH=d.jh at E
      have Q:=(div_eq_iff H).1 E
      linear_combination Q
    · have E:=congrArg Data.jl P
      change t*d.jl/(c*gL)=d.jl at E
      have Q:=(div_eq_iff (mul_ne_zero C L)).1 E
      linear_combination Q

def seed:Fin 3→Data
  | 0 =>⟨0,0,1,1,0,0⟩
  | 1 =>⟨1,0,1,0,0,0⟩
  | 2 =>⟨0,1,0,1,0,0⟩
def equivalent(d e:Data):Prop:=
  ∃gH gL:ℂ,gH≠0∧gL≠0∧act 1 1 gH gL d=e

theorem representative_fixed(k:Fin 3):
    stable (seed k)∧moment (seed k)∧fixed (seed k):=by
  apply (fixed_class _).mpr
  fin_cases k
  · left;norm_num [both,seed]
  · right;left;norm_num [down,seed]
  · right;right;norm_num [up,seed]

theorem represented(d:Data)(S:stable d)(F:fixed d):∃k:Fin 3,equivalent d (seed k):=by
  rcases necessary d S F with ⟨IH,IL,A,B,JH,JL⟩|⟨IH,A,IL,B,JH,JL⟩|⟨IL,B,IH,A,JH,JL⟩
  · refine ⟨0,d.ih⁻¹,d.il⁻¹,inv_ne_zero IH,inv_ne_zero IL,?_⟩
    apply data_ext <;>simp [act,seed,A,B,JH,JL,IH,IL]
  · refine ⟨1,d.ih⁻¹,d.ih⁻¹/d.a,inv_ne_zero IH,div_ne_zero (inv_ne_zero IH) A,?_⟩
    apply data_ext <;>simp [act,seed,IL,B,JH,JL,IH,A] <;>field_simp [IH,A]
  · refine ⟨2,d.il⁻¹/d.b,d.il⁻¹,div_ne_zero (inv_ne_zero IL) B,inv_ne_zero IL,?_⟩
    apply data_ext <;>simp [act,seed,IH,A,JH,JL,IL,B] <;>field_simp [IL,B]

lemma seed_signature(k:Fin 3):
    ((seed k).a≠0 ↔ k=1)∧((seed k).b≠0 ↔ k=2):=by
  fin_cases k <;> norm_num [seed]
theorem distinct_seeds{k l:Fin 3}(E:equivalent (seed k) (seed l)):k=l:=by
  obtain ⟨gH,gL,H,L,P⟩:=E
  have A:=congrArg Data.a P
  have B:=congrArg Data.b P
  have HA:((seed k).a≠0)↔((seed l).a≠0):=by
    rw [←A];simp [act,div_ne_zero_iff,H,L]
  have HB:((seed k).b≠0)↔((seed l).b≠0):=by
    rw [←B];simp [act,div_ne_zero_iff,H,L]
  rw [(seed_signature k).1,(seed_signature l).1] at HA
  rw [(seed_signature k).2,(seed_signature l).2] at HB
  fin_cases k <;>fin_cases l <;>simp_all
#print axioms compensated_action
#print axioms representative_fixed
#print axioms represented
#print axioms distinct_seeds
end AdS5CFT4.Localization.BubbleThree
