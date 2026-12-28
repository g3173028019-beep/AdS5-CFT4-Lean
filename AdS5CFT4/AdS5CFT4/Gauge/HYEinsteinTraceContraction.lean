import AdS5CFT4.Gauge.HYEinsteinConnection
noncomputable section
namespace AdS5CFT4.Gauge.FluidGravity.EJ
attribute [local irreducible] connection
set_option maxHeartbeats 500000 in
theorem trace_contraction {r:ℝ} (hr:r≠0) (F D E z:ℝ):
    chiT (atR r F D E) z= -3*F*r*(1+z)+3*z:=by
  have a:chiT (atR r F D E) z=sum5 (fun k=>bil (connection (atR r F D E) z k 2 3) (fun n=>sum5 (fun j=>connection (atR r F D E) z j k j n)) 2):=by
    have B (a b:Grad→ℝ):bil a b 2=a 0*b 2+a 1*b 1+a 2*b 0:=rfl
    simp only [chiT,sum5,B]
    ring
  rw [a]
  have Q (k:Nat) (K:k<5):bil (connection (atR r F D E) z k 2 3) (fun n=>sum5 (fun j=>connection (atR r F D E) z j k j n)) 2=bil (cols r F D z k 2 3) (trcol r F D z k) 2:=by
    rw [column2 hr F D E z K (by decide),trace_at hr F D E z K]
  rw [sum5,Q 0 (by decide),Q 1 (by decide),Q 2 (by decide),Q 3 (by decide),Q 4 (by decide)]
  norm_num [cols,trcol,bil]
  field_simp [hr] <;>ring
#print axioms trace_contraction
end AdS5CFT4.Gauge.FluidGravity.EJ
