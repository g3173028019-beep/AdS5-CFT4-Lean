import AdS5CFT4.Gauge.HYEinsteinJet
noncomputable section
namespace AdS5CFT4.Gauge.FluidGravity.EJ
def invDiff (b:Base) (z:ℝ) (e i j:Nat) (n:Grad):ℝ:=
  -sum5 (fun a=>sum5 (fun c=>bil (fun k=>bil (inv b z i a) (dg b z e a c) k) (inv b z c j) n))
set_option maxHeartbeats 900000 in
theorem spatial_inverse_derivative {r:ℝ} (hr:r≠0) (f z:ℝ)
    (e j:Fin 3) (i:Fin 2) (n:Grad):
    invDiff (atR r f 0 0) z (2+e.val) i.val (2+j.val) n=
      ig (atR r f 0 0) z (2+e.val) i.val (2+j.val) n:=by
  fin_cases e <;>fin_cases j <;>fin_cases i <;>fin_cases n
  all_goals norm_num [invDiff,ig,bil,inv,dg,atR,sum5,MM,MS,SS,S,M,δ]
  all_goals field_simp [hr] <;>ring
#print axioms spatial_inverse_derivative
end AdS5CFT4.Gauge.FluidGravity.EJ
