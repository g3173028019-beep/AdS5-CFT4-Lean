import AdS5CFT4.Localization.BubbleFirstScreenCompensate
/-! Actual diagonal gauge normalization of each rooted cut.
The active arrows and one or two framings form rooted chains, so no
extra complex orbit invariant remains. Gauge equivalence here is the
literal cleared torus scaling equations on the physical finite nodes. -/
open Finset
noncomputable section
namespace AdS5CFT4.Localization.BubbleFirstScreen

def gaugeEquiv(m:ℕ)(d e:Data):Prop:=
  ∃g:ℕ  →  ℂ,(∀i  ≤  m,g i  ≠  0)∧
    (∀j < m,g (j+1)*d.a j=g j*e.a j)∧
    (∀j < m,g j*d.b j=g (j+1)*e.b j)∧
    g 0*d.ih=e.ih∧g m*d.il=e.il∧d.jh=g 0*e.jh∧d.jl=g m*e.jl

def highPath(d:Data)(i:ℕ):ℂ:=d.ih*∏j∈range i,d.a j
def lowPath(m:ℕ)(d:Data)(i:ℕ):ℂ:=d.il*∏j∈Ico i m,d.b j

theorem high_nonzero {m:ℕ}{d:Data}{k i:ℕ}(D:cut m d k)(I:i < k)(M:i  ≤  m):
    highPath d i  ≠  0:=by
  rcases D with ⟨K,A,B,IH,IL,JH,JL⟩
  unfold highPath
  apply mul_ne_zero (IH.2 (by omega))
  apply prod_ne_zero_iff.mpr
  intro j J
  have E:=mem_range.mp J
  exact (A j (by omega)).2 (by omega)

theorem low_nonzero {m:ℕ}{d:Data}{k i:ℕ}(D:cut m d k)(I:k  ≤  i)(M:i  ≤  m):
    lowPath m d i  ≠  0:=by
  rcases D with ⟨K,A,B,IH,IL,JH,JL⟩
  unfold lowPath
  apply mul_ne_zero (IL.2 (by omega))
  apply prod_ne_zero_iff.mpr
  intro j J
  have E:=mem_Ico.mp J
  exact (B j E.2).2 (I.trans E.1)

theorem high_step(d:Data)(i:ℕ):highPath d (i+1)=highPath d i*d.a i:=by
  unfold highPath;rw [prod_range_succ,mul_assoc]

theorem low_step(m:ℕ)(d:Data)(i:ℕ)(I:i < m):lowPath m d i=d.b i*lowPath m d (i+1):=by
  unfold lowPath
  have E:Ico i m=insert i (Ico (i+1) m):=by
    ext j;simp only [mem_Ico,mem_insert]
    omega
  rw [E,prod_insert (by simp)]
  ring

def normalizer(m k:ℕ)(d:Data)(i:ℕ):ℂ:=
    if i < k then (highPath d i)⁻¹ else (lowPath m d i)⁻¹

theorem normalize_cut {m:ℕ}{d:Data}{k:ℕ}(D:cut m d k):gaugeEquiv m d (seed m k):=by
  let g:=normalizer m k d
  have NZ(i:ℕ)(I:i  ≤  m):g i  ≠  0:=by
    dsimp [g,normalizer]
    split_ifs with H
    · exact inv_ne_zero (high_nonzero D H I)
    · exact inv_ne_zero (low_nonzero D (le_of_not_gt H) I)
  rcases D with ⟨K,A,B,IH,IL,JH,JL⟩
  refine ⟨g,NZ,?_,?_,?_,?_,?_,?_⟩
  · intro i I
    by_cases H:i+1 < k
    · have H0:i < k:=by omega
      dsimp [g,normalizer,seed];rw [if_pos H,if_pos H,if_pos H0,high_step]
      have N0:highPath d i  ≠  0:=high_nonzero ⟨K,A,B,IH,IL,JH,JL⟩ H0 I.le
      have A0:= (A i I).2 H
      field_simp [N0,A0]
    · have E:d.a i=0:=by by_contra! E;exact H ((A i I).1 E)
      simp [seed,H,E]
  · intro i I
    by_cases H:k  ≤  i
    · have J:¬i+1 < k:=by omega
      dsimp [g,normalizer,seed];rw [if_neg (not_lt_of_ge H),if_pos H,if_neg J,low_step m d i I]
      have N0:lowPath m d (i+1)  ≠  0:=low_nonzero ⟨K,A,B,IH,IL,JH,JL⟩ (by omega) (by omega)
      have B0:=(B i I).2 H
      field_simp [N0,B0]
    · have E:d.b i=0:=by by_contra! E;exact H ((B i I).1 E)
      simp [seed,H,E]
  · by_cases H:0 < k
    · simp [g,normalizer,seed,H,highPath,IH.2 H]
    · have E:d.ih=0:=by by_contra! E;exact H (IH.1 E)
      simp [seed,H,E]
  · by_cases H:k ≤ m
    · simp [g,normalizer,seed,H,not_lt_of_ge H,lowPath,IL.2 H]
    · have E:d.il=0:=by by_contra! E;exact H (IL.1 E)
      simp [seed,H,E]
  · simp [seed,JH]
  · simp [seed,JL]

theorem gauge_cut_preserved {m:ℕ}{d e:Data}{k:ℕ}(G:gaugeEquiv m d e)(D:cut m d k):cut m e k:=by
  rcases G with ⟨g,NZ,A,B,IH,IL,JH,JL⟩
  rcases D with ⟨K,DA,DB,DIH,DIL,DJH,DJL⟩
  have EA(i:ℕ)(I:i < m):e.a i ≠ 0 ↔ d.a i ≠ 0:=by
    constructor
    · intro H E
      have X:=A i I
      rw [E,mul_zero] at X
      exact (mul_ne_zero (NZ i I.le) H) X.symm
    · intro H E
      have X:=A i I
      rw [E,mul_zero] at X
      exact (mul_ne_zero (NZ (i+1) (by omega)) H) X
  have EB(i:ℕ)(I:i < m):e.b i ≠ 0 ↔ d.b i ≠ 0:=by
    constructor
    · intro H E
      have X:=B i I
      rw [E,mul_zero] at X
      exact (mul_ne_zero (NZ (i+1) (by omega)) H) X.symm
    · intro H E
      have X:=B i I
      rw [E,mul_zero] at X
      exact (mul_ne_zero (NZ i I.le) H) X
  refine ⟨K,fun i I=>(EA i I).trans (DA i I),fun i I=>(EB i I).trans (DB i I),?_,?_,?_,?_⟩
  · rw [←IH]
    exact (mul_ne_zero_iff_left (NZ 0 (by omega))).trans DIH
  · rw [←IL]
    exact (mul_ne_zero_iff_left (NZ m le_rfl)).trans DIL
  · exact (mul_eq_zero.mp (JH.symm.trans DJH)).resolve_left (NZ 0 (by omega))
  · exact (mul_eq_zero.mp (JL.symm.trans DJL)).resolve_left (NZ m le_rfl)

theorem fixed_representative(m:ℕ)(d:Data)(S:stable m d)(F:fixed m d):
    ∃k:Fin (m+2),gaugeEquiv m d (seed m k.val):=by
  obtain ⟨k,K⟩:=necessary_cut m d S F
  exact ⟨⟨k,by have:=K.1;omega⟩,normalize_cut K⟩

theorem distinct_representatives(m:ℕ)(k l:Fin (m+2))(H:gaugeEquiv m (seed m k) (seed m l)):k=l:=by
  have A:=gauge_cut_preserved H (seed_cut m k (by have:=k.isLt;omega))
  exact Fin.val_injective (cut_unique A (seed_cut m l (by have:=l.isLt;omega)))

#print axioms fixed_representative
#print axioms distinct_representatives
end AdS5CFT4.Localization.BubbleFirstScreen
end
