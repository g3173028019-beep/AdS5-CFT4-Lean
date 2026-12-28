import AdS5CFT4.Gauge.HYEinsteinColumns
noncomputable section
namespace AdS5CFT4.Gauge.FluidGravity.EJ
set_option maxHeartbeats 900000 in
theorem columns2 {r:ℝ} (hr:r≠0) (F D E z:ℝ) (k j:Fin 5):
    connection (atR r F D E) z k 2 j=cols r F D z k 2 j:=by
  fin_cases k <;>fin_cases j <;>funext n <;>fin_cases n
  all_goals norm_num [connection,cols,atR,sum5,bil,inv,low,dg,rg,M,MM,MMt,MS,SS,S,δ]
  all_goals field_simp [hr] <;>ring
#print axioms columns2
end AdS5CFT4.Gauge.FluidGravity.EJ
