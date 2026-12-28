import AdS5CFT4.Perturbative.SL2FullRTTRMatrix

/-! Actual ordered monodromy over a list of distinct sites.
The local intertwining and true cross-site operator commutation
propagate to the whole noncompact chain; not an input RTT algebra. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SL2.FullRTT
open Matrix Complex

theorem train_step {A:Type*}[Monoid A](R a b c d:A)
    (cb:Commute c b)(ad:Commute a d)
    (hab:R*(a*b)=(b*a)*R)(hcd:R*(c*d)=(d*c)*R):
    R*((a*c)*(b*d))=((b*d)*(a*c))*R:=by
  calc
    _ = R*(a*((c*b)*d)) := by simp only [mul_assoc]
    _ = R*((a*b)*(c*d)) := by rw [cb.eq];simp only [mul_assoc]
    _ = (R*(a*b))*(c*d) := by simp only [mul_assoc]
    _ = (b*a)*(R*(c*d)) := by rw [hab];simp only [mul_assoc]
    _ = b*((a*d)*(c*R)) := by rw [hcd];simp only [mul_assoc]
    _ = _ := by rw [ad.eq];simp only [mul_assoc]

def mono {n:ℕ}(sites:List (Fin n))(u:ℂ):Aux (Op n):=
    sites.foldr (fun i A=>Lax i u*A) 1
@[simp] theorem mono_nil {n:ℕ}(u:ℂ):mono ([]:List (Fin n)) u=1:=rfl
@[simp] theorem mono_cons {n:ℕ}(i:Fin n)(s:List (Fin n))(u:ℂ):
    mono (i::s) u=Lax i u*mono s u:=rfl

theorem site_tail_12 {n:ℕ}(i:Fin n)(s:List (Fin n))(u v:ℂ)(h:i∉s):
    Commute (lift1 (Lax i u)) (lift2 (mono s v)):=by
  induction s with
  | nil => rw [mono_nil,lift2_one];exact Commute.one_right _
  | cons j t ih =>
    have H: i≠j ∧ i∉t:=by simpa using h
    rw [mono_cons,lift2_mul]
    exact (actual_distinct_lifts H.1 u v).mul_right (ih H.2)

theorem tail_site_12 {n:ℕ}(i:Fin n)(s:List (Fin n))(u v:ℂ)(h:i∉s):
    Commute (lift1 (mono s u)) (lift2 (Lax i v)):=by
  induction s with
  | nil => rw [mono_nil,lift1_one];exact Commute.one_left _
  | cons j t ih =>
    have H: i≠j ∧ i∉t:=by simpa using h
    rw [mono_cons,lift1_mul]
    exact (actual_distinct_lifts H.1.symm u v).mul_left (ih H.2)

theorem actual_monodromy_RTT {n:ℕ}(s:List (Fin n))(hs:s.Nodup)(u v:ℂ):
    auxR (u-v)*(lift1 (mono s u)*lift2 (mono s v))=
      (lift2 (mono s v)*lift1 (mono s u))*auxR (u-v):=by
  induction s with
  | nil => simp [lift1_one,lift2_one]
  | cons i t ih =>
    obtain ⟨H,T⟩:=List.nodup_cons.mp hs
    rw [mono_cons,mono_cons,lift1_mul,lift2_mul]
    exact train_step _ _ _ _ _ (tail_site_12 i t u v H) (site_tail_12 i t u v H)
      (actual_local_RLL i u v) (ih T)

def fullMono (n:ℕ)(u:ℂ):Aux (Op n):=mono (List.ofFn (fun i:Fin n=>i)) u

theorem actual_full_RTT (n:ℕ)(u v:ℂ):
    auxR (u-v)*(lift1 (fullMono n u)*lift2 (fullMono n v))=
      (lift2 (fullMono n v)*lift1 (fullMono n u))*auxR (u-v):=by
  unfold fullMono
  apply actual_monodromy_RTT
  exact List.nodup_ofFn.mpr Function.injective_id

#print axioms actual_monodromy_RTT
#print axioms actual_full_RTT
end AdS5CFT4.Perturbative.SL2.FullRTT
