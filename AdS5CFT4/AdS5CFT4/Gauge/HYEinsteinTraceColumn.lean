import AdS5CFT4.Gauge.HYEinsteinColumns
noncomputable section
namespace AdS5CFT4.Gauge.FluidGravity.EJ
def trcol (r F D z:ℝ) (k:Nat):Grad→ℝ:=
  ![if (k=1) then 3/r else 0,0,if (k=1) then -2*D*F*(z+1)^2 else 0]
set_option maxHeartbeats 400000 in
theorem trace_column {r:ℝ} (hr:r≠0) (F D E z:ℝ) (k:Fin 5):
    (fun n=>sum5 (fun a=>connection (atR r F D E) z a k a n))=trcol r F D z k:=by
  fin_cases k <;>funext n <;>fin_cases n
  all_goals norm_num [connection,trcol,atR,sum5,bil,inv,low,dg,rg,M,MM,MMt,MS,SS,S,δ]
  all_goals field_simp [hr] <;>ring
theorem trace_at {r:ℝ} (hr:r≠0) (F D E z:ℝ) {k:Nat} (K:k<5):
    (fun n=>sum5 (fun a=>connection (atR r F D E) z a k a n))=trcol r F D z k :=
  trace_column hr F D E z ⟨k,K⟩
#print axioms trace_column
end AdS5CFT4.Gauge.FluidGravity.EJ
