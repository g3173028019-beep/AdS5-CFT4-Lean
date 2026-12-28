import AdS5CFT4.SUSY.FullMixedStableSplit
import AdS5CFT4.SUSY.FullMixedFirstOrderParity
/-! Actual trace-count parity on the stable physical quotient.
The verified planar routing preserves it and the join/split
part reverses it. Derive the first-order spectral selection
rule only after the real trace relation kernel is imposed. -/
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open Finset Equiv.Perm
open scoped Classical BigOperators

def signC (s:ℤˣ):ℂ:=if s=1 then 1 else -1
lemma signC_neg (s:ℤˣ):signC (-s)= -signC s:=by
  rcases Int.units_eq_one_or s with E|E <;>simp [signC,E]
lemma signC_square (s:ℤˣ):signC s*signC s=1:=by
  rcases Int.units_eq_one_or s with E|E <;>simp [signC,E]

def traceParity {K L m:ℕ}:Module.End ℂ (TraceCoord K L m):=
  signPart 1-signPart (-1)
lemma signPart_coord {K L m:ℕ}(s:ℤˣ)(v:TraceCoord K L m)(t:TraceTag K L m):
    signPart s v t=if sign t.2=s then v t else 0:=by
  by_cases H:sign t.2=s
  · have E:(Finsupp.lapply t).comp (signPart s)=Finsupp.lapply t:=by
      apply Finsupp.lhom_ext
      intro u z
      simp only [LinearMap.comp_apply,Finsupp.lapply_apply,signPart_single]
      by_cases C:u=t
      · subst u;simp [H]
      · by_cases D:sign u.2=s <;>simp [C,D]
    rw [if_pos H]
    exact LinearMap.congr_fun E v
  · have E:(Finsupp.lapply t).comp (signPart s)=(0:TraceCoord K L m→ₗ[ℂ]ℂ):=by
      apply Finsupp.lhom_ext
      intro u z
      simp only [LinearMap.comp_apply,Finsupp.lapply_apply,signPart_single,LinearMap.zero_apply]
      by_cases C:u=t
      · subst u;simp [H]
      · by_cases D:sign u.2=s <;>simp [C,D]
    rw [if_neg H]
    exact LinearMap.congr_fun E v
lemma parity_coord {K L m:ℕ}(v:TraceCoord K L m)(t:TraceTag K L m):
    traceParity v t=signC (sign t.2)*v t:=by
  unfold traceParity
  simp only [LinearMap.sub_apply,Finsupp.sub_apply,signPart_coord]
  rcases Int.units_eq_one_or (sign t.2) with E|E <;>simp [signC,E]

theorem parity_square {K L m:ℕ}(v:TraceCoord K L m):traceParity (traceParity v)=v:=by
  ext t
  rw [parity_coord,parity_coord,←mul_assoc,signC_square,one_mul]

lemma parity_single {K L m:ℕ}(t:TraceTag K L m)(z:ℂ):
    traceParity (Finsupp.single t z)=signC (sign t.2) • Finsupp.single t z:=by
  ext u
  rw [parity_coord]
  by_cases H:u=t
  · subst u;rfl
  · simp [Finsupp.single_apply,Ne.symm H]

lemma planar_column_support {K L m:ℕ}(h:LPair K L→LPair K L→ℂ)(t w:TraceTag K L m)
    (H:sign w.2≠sign t.2):(routeColumn planarRoutes h t) w=0 :=by
  change (Finsupp.lapply (R:=ℂ) w) (routeColumn planarRoutes h t)=0
  simp only [routeColumn,map_sum,map_smul,Finsupp.lapply_apply,smul_eq_mul]
  apply sum_eq_zero
  intro r _
  apply sum_eq_zero
  intro j _
  apply sum_eq_zero
  intro u _
  rw [planar_support _ _ _ _ _ H,mul_zero]
lemma nonplanar_column_support {K L m:ℕ}(h:LPair K L→LPair K L→ℂ)(t w:TraceTag K L m)
    (H:sign w.2≠-sign t.2):(routeColumn nonplanarRoutes h t) w=0 :=by
  change (Finsupp.lapply (R:=ℂ) w) (routeColumn nonplanarRoutes h t)=0
  simp only [routeColumn,map_sum,map_smul,Finsupp.lapply_apply,smul_eq_mul]
  apply sum_eq_zero
  intro r _
  apply sum_eq_zero
  intro j _
  apply sum_eq_zero
  intro u _
  rw [nonplanar_support _ _ _ _ _ H,mul_zero]

lemma parity_support {K L m:ℕ}(v:TraceCoord K L m)(s:ℤˣ)
    (H:∀w:TraceTag K L m,sign w.2≠s→v w=0):traceParity v=signC s • v:=by
  ext w
  rw [parity_coord]
  change signC (sign w.2)*v w=signC s*v w
  by_cases J:sign w.2=s
  · rw [J]
  · rw [H w J,mul_zero,mul_zero]

theorem planar_parity {K L m:ℕ}(h:LPair K L→LPair K L→ℂ):
    traceParity (K:=K) (L:=L) (m:=m)*planarH h=planarH h*traceParity :=by
  apply Finsupp.lhom_ext
  intro t z
  change traceParity (planarH h (Finsupp.single t z))=planarH h (traceParity (Finsupp.single t z))
  rw [parity_single,map_smul]
  simp only [planarH,Finsupp.linearCombination_single,map_smul]
  rw [parity_support _ (sign t.2) (planar_column_support h t),smul_comm]

theorem nonplanar_parity {K L m:ℕ}(h:LPair K L→LPair K L→ℂ):
    traceParity (K:=K) (L:=L) (m:=m)*nonplanarH h=-(nonplanarH h*traceParity) :=by
  apply Finsupp.lhom_ext
  intro t z
  change traceParity (nonplanarH h (Finsupp.single t z))= -nonplanarH h (traceParity (Finsupp.single t z))
  rw [parity_single,map_smul]
  simp only [nonplanarH,Finsupp.linearCombination_single,map_smul]
  rw [parity_support _ (-sign t.2) (nonplanar_column_support h t),signC_neg,neg_smul,smul_neg,smul_comm]

lemma stable_parity_kernel {K L m:ℕ}:
    stableKernel K L m≤(stableKernel K L m).comap traceParity:=by
  intro v H
  change traceSynthesis (N:=m+2) (traceParity v)=0
  change traceSynthesis (N:=m+2) v=0 at H
  simp only [traceParity,LinearMap.sub_apply,map_sub]
  rw [stable_signed_relation (N:=m+2) (M:=m+2) le_rfl (by omega) 1 v H,
    stable_signed_relation (N:=m+2) (M:=m+2) le_rfl (by omega) (-1) v H,sub_zero]
def stableParity {K L m:ℕ}:Module.End ℂ (StableQuot K L m):=
  (stableKernel K L m).mapQ (stableKernel K L m) traceParity stable_parity_kernel

lemma stable_JJ {K L m:ℕ}(v:StableQuot K L m):stableParity (stableParity v)=v:=by
  obtain ⟨w,rfl⟩:∃w,(stableKernel K L m).mkQ w=v:=(stableKernel K L m).mkQ_surjective v
  change (stableKernel K L m).mkQ (traceParity (traceParity w))=(stableKernel K L m).mkQ w
  rw [parity_square]
lemma stable_JA {K L m:ℕ}(h:LPair K L→LPair K L→ℂ)(v:StableQuot K L m):
    stableParity (stablePlanarH h v)=stablePlanarH h (stableParity v):=by
  obtain ⟨w,rfl⟩:∃w,(stableKernel K L m).mkQ w=v:=(stableKernel K L m).mkQ_surjective v
  change (stableKernel K L m).mkQ (traceParity (planarH h w))=
    (stableKernel K L m).mkQ (planarH h (traceParity w))
  exact congrArg (stableKernel K L m).mkQ (LinearMap.congr_fun (planar_parity h) w)
lemma stable_JB {K L m:ℕ}(h:LPair K L→LPair K L→ℂ)(v:StableQuot K L m):
    stableParity (stableNonplanarH h v)= -stableNonplanarH h (stableParity v):=by
  obtain ⟨w,rfl⟩:∃w,(stableKernel K L m).mkQ w=v:=(stableKernel K L m).mkQ_surjective v
  change (stableKernel K L m).mkQ (traceParity (nonplanarH h w))=
    -(stableKernel K L m).mkQ (nonplanarH h (traceParity w))
  rw [←map_neg]
  exact congrArg (stableKernel K L m).mkQ (LinearMap.congr_fun (nonplanar_parity h) w)

theorem actual_stable_first_order {K L m:ℕ}(h:LPair K L→LPair K L→ℂ)(e μ:ℂ)
    (v w:StableQuot K L m)(hv:v≠0)(Eig:stablePlanarH h v=e • v)
    (simple:∀x,stablePlanarH h x=e • x→∃c:ℂ,x=c • v)
    (noJordan:∀x,stablePlanarH h x-e • x≠v)
    (First:stablePlanarH h w+stableNonplanarH h v=e • w+μ • v):μ=0 :=
  first_order_no_shift (stablePlanarH h) (stableNonplanarH h) stableParity
    stable_JJ (stable_JA h) (stable_JB h) e μ v w hv Eig simple noJordan First

#print axioms stable_JA
#print axioms stable_JB
#print axioms actual_stable_first_order
end AdS5CFT4.SUSY.FullMixed
