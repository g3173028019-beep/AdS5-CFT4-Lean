import Mathlib.Topology.Covering.FundamentalGroupCircle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Convex
/-! The thermal AdS or spatial-soliton time circle is an actual
noncontractible AddCircle β factor: any continuous disk worldsheet
with boundary of nonzero thermal winding would contract that loop
after projecting to Euclidean time, which is impossible. This
argument allows arbitrary spectator coordinates and even nonsmooth
continuous disk maps; it is not a claim about all worldsheet
topologies or summing the gravitational ensemble. -/
noncomputable section
namespace AdS5CFT4.Moduli.Polyakov
open Complex Set unitInterval
open scoped ContinuousMap

abbrev Disk:=↥(Metric.closedBall (0:ℂ) 1)

def center:Disk:=⟨0,by simp⟩
def base:Disk:=⟨1,by simp [Metric.mem_closedBall,dist_zero_right]⟩
def boundary(t:I):Disk:=⟨Complex.exp (((2*Real.pi*(t:ℝ):ℝ):ℂ)*Complex.I),by
  rw [Metric.mem_closedBall,dist_zero_right,Complex.norm_exp_ofReal_mul_I]⟩

theorem boundary_zero:boundary 0=base:=by
  apply Subtype.ext
  simp [boundary,base]

theorem boundary_one:boundary 1=base:=by
  apply Subtype.ext
  simp [boundary,base,Complex.exp_two_pi_mul_I]

theorem boundary_continuous:Continuous boundary:=by unfold boundary;fun_prop

def boundaryLoop:Path base base where
  toFun:=boundary
  continuous_toFun:=boundary_continuous
  source':=boundary_zero
  target':=boundary_one

instance diskContractible:ContractibleSpace Disk:=
  (convex_closedBall (0:ℂ) 1).contractibleSpace ⟨0,center.property⟩

theorem boundary_disk_null:boundaryLoop.Homotopic (Path.refl base):=
  SimplyConnectedSpace.paths_homotopic _ _

theorem no_wound_circle_disk(β:ℝ)(hb:0<β)(n:ℤ)(hn:n≠0)
    (F:C(Disk,AddCircle β))(H:∀t:I,F (boundary t)=AddCircle.zsmulLoop β 0 n t):False:=by
  letI:Fact (0<β):=⟨hb⟩
  have E:F base=((0:ℝ):AddCircle β):=by
    have E0:=H 0
    rw [boundary_zero] at E0
    simpa using E0
  obtain ⟨K⟩:=boundary_disk_null.map F
  have P:(boundaryLoop.map F.continuous).cast E.symm E.symm=AddCircle.zsmulLoop β 0 n:=by
    ext t
    exact H t
  have Q:((Path.refl base).map F.continuous).cast E.symm E.symm=Path.refl ((0:ℝ):AddCircle β):=by
    ext t
    exact E
  have K2:=K.pathCast E.symm E.symm
  rw [P,Q] at K2
  have Z:(.of (.mk (AddCircle.zsmulLoop β 0 n)):FundamentalGroup (AddCircle β) ((0:ℝ):AddCircle β))=1:=by
    rw [FundamentalGroup.one_def]
    apply congrArg CategoryTheory.End.of
    exact Quotient.sound ⟨K2⟩
  have W:=AddCircle.windingNumber_zsmulLoop (p:=β) 0 n
  rw [Z] at W
  have W0:AddCircle.windingNumber (1:FundamentalGroup (AddCircle β) ((0:ℝ):AddCircle β))=0:=by
    unfold AddCircle.windingNumber
    rw [map_one]
    rfl
  exact hn (W.symm.trans W0)

/-- Any spectator target (including all non-time coordinates of
thermal AdS or AdS soliton) cannot evade the obstruction while
the thermal time projection is globally defined. -/
theorem actual_no_polyakov_disk{X:Type*}[TopologicalSpace X](β:ℝ)(hb:0<β)(n:ℤ)(hn:n≠0)
    (F:C(Disk,AddCircle β×X))(H:∀t:I,(F (boundary t)).1=AddCircle.zsmulLoop β 0 n t):False:=
  no_wound_circle_disk β hb n hn (ContinuousMap.fst.comp F) H

#print axioms boundary_disk_null
#print axioms no_wound_circle_disk
#print axioms actual_no_polyakov_disk
end AdS5CFT4.Moduli.Polyakov
