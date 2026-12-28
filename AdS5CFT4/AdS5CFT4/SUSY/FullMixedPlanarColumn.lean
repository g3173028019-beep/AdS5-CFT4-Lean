import AdS5CFT4.SUSY.FullMixedPlanarRoutes
/-! Read the exact planar/nonplanar decomposition in each actual
one-loop multitrace column; finite h and fixed word length. -/
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open Finset
open scoped Classical BigOperators
def routeColumn {K L m:ℕ} (route:LPair K L→(Fin (m+2)→Label K L)→
    Equiv.Perm (Fin (m+2))→Fin (m+2)→Fin (m+1)→TraceCoord K L m)
    (h:LPair K L→LPair K L→ℂ) (t:TraceTag K L m) : TraceCoord K L m :=
  ∑r:Fin (m+2),∑j:Fin (m+1),∑u:LPair K L,
    ((-1/2:ℂ)*h u (t.1 r,t.1 (secondSlot r j))*labelPhase t.1 r j) •
      route u t.1 t.2 r j

private lemma distributed_route {V:Type*} [AddCommGroup V] [Module ℂ V] 
    (n h p:ℂ) (P Q:V) (hn:n≠0):
    ((-1/(2*n))*h*p) • (n • P+Q)=
      ((-1/2:ℂ)*h*p) • P+n⁻¹ • (((-1/2:ℂ)*h*p) • Q) := by
  rw [smul_add,smul_smul,smul_smul]
  have E:(-1/(2*n))*h*p*n=(-1/2:ℂ)*h*p := by field_simp
  have F:(-1/(2*n))*h*p=n⁻¹*((-1/2:ℂ)*h*p) := by field_simp
  rw [E,F]

theorem exact_column {K L m:ℕ} {N:ℕ} (hn:0<N)
    (h:LPair K L→LPair K L→ℂ) (t:TraceTag K L m):
    traceColumn N h t=routeColumn planarRoutes h t+(N:ℂ)⁻¹ • routeColumn nonplanarRoutes h t := by
  unfold traceColumn routeColumn
  simp only [smul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro r _
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro u _
  rw [exact_routes]
  apply distributed_route
  exact_mod_cast hn.ne' 


#print axioms exact_column
end AdS5CFT4.SUSY.FullMixed
