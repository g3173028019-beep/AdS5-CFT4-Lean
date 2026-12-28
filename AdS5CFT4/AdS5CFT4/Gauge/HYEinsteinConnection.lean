import AdS5CFT4.Gauge.HYEinsteinColumnX
import AdS5CFT4.Gauge.HYEinsteinColumnY
import AdS5CFT4.Gauge.HYEinsteinTraceColumn
noncomputable section
namespace AdS5CFT4.Gauge.FluidGravity.EJ
theorem column2 {r:ℝ} (hr:r≠0) (F D E z:ℝ) {k j:Nat} (K:k<5) (J:j<5):
    connection (atR r F D E) z k 2 j=cols r F D z k 2 j:=columns2 hr _ _ _ _ ⟨k,K⟩ ⟨j,J⟩
theorem column3 {r:ℝ} (hr:r≠0) (F D E z:ℝ) {k j:Nat} (K:k<5) (J:j<5):
    connection (atR r F D E) z k 3 j=cols r F D z k 3 j:=columns3 hr _ _ _ _ ⟨k,K⟩ ⟨j,J⟩
end AdS5CFT4.Gauge.FluidGravity.EJ
