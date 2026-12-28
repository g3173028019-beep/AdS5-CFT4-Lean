import AdS5CFT4.Localization.DefectQuarticDynamic
import AdS5CFT4.Localization.DefectQuarticZClosed
/-! # Measured z-integral of single R tensor in the opposite order
Combines all four radial moment families at the actual absolute
horizontal distances. The equality holds outside finitely many
horizontal coordinates, enough for Bochner Fubini once global
L¹ is verified. No individual nonintegrable terms are used.
-/
open Real Set Filter MeasureTheory
noncomputable section
namespace AdS5CFT4.Localization.DefectQuarticDynamicZ
open DefectQuarticDynamic DefectQuarticZClosed

def swap(w:Distances):Distances:=⟨w.b,w.a,w.d,w.B,w.A,w.D,w.AB.symm,w.BD,w.AD⟩
def radial(t a b d:ℝ):ℝ:=3*v111 a b d-2*(v212 a b d+v211 b a d+v211 a b d+(1-t)^2*v212 b a d)+8*(1-t)*v222 a b d
theorem raw_moments(t a b d z:ℝ):
    raw t a b d z=3*m111 a b d z-2*(m212 a b d z+m211 b a d z+m211 a b d z+
       (1-t)^2*m212 b a d z)+8*(1-t)*m222 a b d z:=by
  unfold raw m111 m211 m212 m222 D DefectQuarticCauchy.den
  simp only [div_eq_mul_inv,mul_inv,←inv_pow]
  ring
theorem measured_z(t:ℝ)(w:Distances):(∫z in Ioi (0:ℝ),raw t w.a w.b w.d z)=π*radial t w.a w.b w.d:=by
  have i:= (L1_111 w).const_mul 3
  have j:=L1_212 w
  have k:IntegrableOn (m211 w.b w.a w.d) (Ioi 0):=L1_211 (swap w)
  have m:=L1_211 w
  have n:IntegrableOn (fun z:ℝ ↦(1-t)^2*m212 w.b w.a w.d z) (Ioi 0):=(L1_212 (swap w)).const_mul _
  have r:IntegrableOn (fun z:ℝ ↦8*(1-t)*m222 w.a w.b w.d z) (Ioi 0):=(L1_222 w).const_mul _
  have h1:IntegrableOn (fun z:ℝ ↦m212 w.a w.b w.d z+m211 w.b w.a w.d z) (Ioi 0):=j.add k
  have h2:IntegrableOn (fun z:ℝ ↦m212 w.a w.b w.d z+m211 w.b w.a w.d z+m211 w.a w.b w.d z) (Ioi 0):=h1.add m
  have h3:IntegrableOn (fun z:ℝ ↦m212 w.a w.b w.d z+m211 w.b w.a w.d z+m211 w.a w.b w.d z+(1-t)^2*m212 w.b w.a w.d z) (Ioi 0):=h2.add n
  have hs:IntegrableOn (fun z:ℝ ↦3*m111 w.a w.b w.d z-2*(m212 w.a w.b w.d z+m211 w.b w.a w.d z+m211 w.a w.b w.d z+(1-t)^2*m212 w.b w.a w.d z)) (Ioi 0):=i.sub (h3.const_mul 2)
  have kI: (∫z in Ioi (0:ℝ),m211 w.b w.a w.d z)=π*v211 w.b w.a w.d:=integral211 (swap w)
  have nI: (∫z in Ioi (0:ℝ),m212 w.b w.a w.d z)=π*v212 w.b w.a w.d:=integral212 (swap w)
  simp_rw [raw_moments]
  rw [integral_add hs r,integral_sub i (h3.const_mul 2),integral_const_mul,
    integral_const_mul,integral_add h2 n,integral_add h1 m,integral_add j k,
    integral_const_mul,integral_const_mul,integral111 w,integral212 w,kI,
    integral211 w,nI,integral222 w]
  simp [swap,radial];ring

def exceptional(t:ℝ):Set ℝ:={0,t,1,t/2,1/2,(t+1)/2}
def outside{t x:ℝ}(T0:0<t)(T1:t<1)(E:x∉exceptional t):
    Distances:=by
  have N0:x≠0:=by intro H;apply E;simp [exceptional,H]
  have Nt:x≠t:=by intro H;apply E;simp [exceptional,H]
  have N1:x≠1:=by intro H;apply E;simp [exceptional,H]
  have Nhalf:x≠t/2:=by intro H;apply E;simp [exceptional,H]
  have Nmid:x≠1/2:=by intro H;apply E;simp [exceptional,H]
  have Nlast:x≠(t+1)/2:=by intro H;apply E;simp [exceptional,H]
  have A:0 < |x|:=abs_pos.mpr N0
  have B:0 < |x-t|:=abs_pos.mpr (sub_ne_zero.mpr Nt)
  have C:0 < |x-1|:=abs_pos.mpr (sub_ne_zero.mpr N1)
  refine ⟨|x|,|x-t|,|x-1|,A,B,C,?_,?_,?_⟩
  · intro H
    have J:=congrArg (fun z:ℝ ↦z^2) H
    simp only [sq_abs] at J
    have K:t*(2*x-t)=0:=by nlinarith only [J]
    rcases mul_eq_zero.mp K with K|K
    · exact T0.ne' K
    · exact Nhalf (by linarith)
  · intro H
    have J:=congrArg (fun z:ℝ ↦z^2) H
    simp only [sq_abs] at J
    exact Nmid (by nlinarith only [J])
  · intro H
    have J:=congrArg (fun z:ℝ ↦z^2) H
    simp only [sq_abs] at J
    have K:(1-t)*(2*x-t-1)=0:=by nlinarith only [J]
    rcases mul_eq_zero.mp K with K|K
    · exact (sub_pos.mpr T1).ne' K
    · exact Nlast (by linarith)

theorem actual_z{t x:ℝ}(T0:0<t)(T1:t<1)(E:x∉exceptional t):
    (∫z in Ioi (0:ℝ),original t z x)=π*radial t |x| |x-t| |x-1|:=by
  have W:(fun z:ℝ ↦original t z x)=ᵐ[volume.restrict (Ioi (0:ℝ))]
      (fun z ↦raw t |x| |x-t| |x-1| z):=by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with z Z
    rw [literal_channel (mem_Ioi.mp Z),raw_abs]
  rw [integral_congr_ae W]
  exact measured_z t (outside T0 T1 E)

theorem exceptional_null(t:ℝ):volume (exceptional t)=0:=by exact (show (exceptional t).Finite by unfold exceptional; simp).measure_zero volume
theorem ae_z{t:ℝ}(T0:0<t)(T1:t<1):
    (fun x:ℝ ↦∫z in Ioi (0:ℝ),original t z x)=ᵐ[volume](fun x ↦π*radial t |x| |x-t| |x-1|):=by
  have H:∀ᵐx:ℝ ∂volume,x∉exceptional t:=by
    rw [ae_iff];simpa using exceptional_null t
  filter_upwards [H] with x E
  exact actual_z T0 T1 E
#print axioms measured_z
#print axioms actual_z
#print axioms ae_z
end AdS5CFT4.Localization.DefectQuarticDynamicZ
