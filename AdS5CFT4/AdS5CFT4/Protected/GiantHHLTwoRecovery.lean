import AdS5CFT4.Protected.GiantHHLCubicRead
import AdS5CFT4.Protected.GiantHHLColumn
/-! Recovery of the real unit 20′ component in a genuine finite-N
column Schur state. The probe's tensor-stripped null-square coefficient
has a factor two for the particular real normalized component; the
radius dictionary is the original D3 J=N cos²θ. -/
noncomputable section
namespace AdS5CFT4.Protected.GiantHHL
open Real
theorem actual_two {N J:ℕ}(hN:0<N)(hJ:J≤N)(s c:ℝ)(hs:s^2+c^2=1)(hj:(J:ℝ)=N*c^2):
 probe₂ N s c/2=NumberPrimary.normalized (Exterior.column N J):=by
 have hn:0<(N:ℝ):=by exact_mod_cast hN
 rw [worldvolume₂ hs N hn,column_real hJ,hj]
 field_simp [hn.ne',(sqrt_pos.mpr (by norm_num:0<(2:ℝ))).ne']
 rw [sq_sqrt (by norm_num:0≤(2:ℝ))];ring
end AdS5CFT4.Protected.GiantHHL
#print axioms AdS5CFT4.Protected.GiantHHL.actual_two
