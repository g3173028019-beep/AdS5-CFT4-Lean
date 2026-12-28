import AdS5CFT4.Perturbative.MirrorPoleHigherPeriod

/-! Direct finite partial-fraction integration over the common real
interval. This bridge handles only a supplied literal finite pole
expansion equal to an integrable physical rational kernel; existence
and exact coefficients of the all-Q S=4 expansion are separate. -/
noncomputable section
namespace AdS5CFT4.Perturbative.MirrorPolePeriod
open Complex Filter Set MeasureTheory
open scoped Topology Interval BigOperators

def term(a b:ℝ)(n:ℕ)(c:ℂ)(x:ℝ):ℂ:=c*(atom a b x)^(n+1)
def period(b:ℝ)(n:ℕ)(c:ℂ):ℂ:=
  if n=0 then c*((if 0<b then Real.pi else -Real.pi:ℝ):ℂ)*I else 0

theorem term_period(a b:ℝ)(B:b≠0)(n:ℕ)(c:ℂ):
    Tendsto (fun r:ℝ=>∫x in -r..r,term a b n c x) atTop (𝓝 (period b n c)):=by
  unfold term period
  by_cases N:n=0
  · subst n
    simpa [intervalIntegral.integral_const_mul,mul_assoc] using
      (actual_simple_pole_period a b B).const_mul c
  · have H:0<n:=Nat.pos_of_ne_zero N
    simpa [N,intervalIntegral.integral_const_mul] using
      (actual_higher_period a b B n H).const_mul c

theorem finite_kernel_period {ι:Type*}[DecidableEq ι](s:Finset ι)
    (a b:ι→ℝ)(n:ι→ℕ)(c:ι→ℂ)(B:∀ i∈s,b i≠0):
    Tendsto (fun r:ℝ=>∫x in -r..r,∑i∈s,term (a i) (b i) (n i) (c i) x)
      atTop (𝓝 (∑i∈s,period (b i) (n i) (c i))):=by
  induction s using Finset.induction_on with
  | empty=>simp
  | @insert i s M ih=>
    have K:=term_period (a i) (b i) (B i (Finset.mem_insert_self _ _)) (n i) (c i)
    have J:=ih (fun j Y=>B j (Finset.mem_insert_of_mem Y))
    have H:=K.add J
    have L:Continuous (term (a i) (b i) (n i) (c i)):=by
      unfold term
      exact continuous_const.mul ((atom_cont _ _ (B i (Finset.mem_insert_self _ _))).pow _)
    have C:Continuous (fun x:ℝ=>∑j∈s,term (a j) (b j) (n j) (c j) x):=by
      apply continuous_finsetSum
      intro j Y
      unfold term
      exact continuous_const.mul ((atom_cont _ _ (B j (Finset.mem_insert_of_mem Y))).pow _)
    rw [Finset.sum_insert M]
    convert H using 1
    funext r
    simp_rw [Finset.sum_insert M]
    rw [intervalIntegral.integral_add (L.intervalIntegrable _ _) (C.intervalIntegrable _ _)]

/-- The actual Lebesgue measure integral of the whole rational kernel
equals the common-cutoff period. Individual 1/(x−p) terms need not
be absolutely integrable and are not incorrectly integrated separately. -/
theorem actual_L1_kernel_period {ι:Type*}[DecidableEq ι](s:Finset ι)
    (a b:ι→ℝ)(n:ι→ℕ)(c:ι→ℂ)(B:∀ i∈s,b i≠0)
    (f:ℝ→ℂ)(L:Integrable f)(H:∀ x,f x=∑i∈s,term (a i) (b i) (n i) (c i) x):
    (∫ x,f x)=∑i∈s,period (b i) (n i) (c i):=by
  have E:=intervalIntegral_tendsto_integral L tendsto_neg_atTop_atBot tendsto_id
  have J:=finite_kernel_period s a b n c B
  simp_rw [H] at E
  -- rewriting E's target as the literal sum also rewrites its integral;
  -- the equality below restores the original f.
  have W:f=(fun x=>∑i∈s,term (a i) (b i) (n i) (c i) x):=funext H
  rw [W]
  exact tendsto_nhds_unique E J

#print axioms actual_L1_kernel_period
end AdS5CFT4.Perturbative.MirrorPolePeriod
