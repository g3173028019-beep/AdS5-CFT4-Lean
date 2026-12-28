import AdS5CFT4.Moduli.SU2MonopoleHedgehog
import AdS5CFT4.Moduli.SU2MonopoleProfiles
/-! Full Cartesian PS Bogomolny bridge awaits the two composed
derivative receipts in SU2MonopoleHedgehog. -/
noncomputable section
namespace AdS5CFT4.Moduli.SU2Monopole
open AdS5CFT4.Moduli.D3BornInfeld (Vec)
theorem actual_PS_bogomolny {v:ℝ}(vp:0<v){x:Vec}(xp:x≠0):
    actualB (PSK v) x=fun i a=> -actualD (PSK v) (PSH v) x i a:=by
  exact actual_bogomolny xp (PSK_jet vp (radius_pos xp)) (PSH_jet vp (radius_pos xp)) rfl rfl
#print axioms actual_PS_bogomolny
end AdS5CFT4.Moduli.SU2Monopole
