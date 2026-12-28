import AdS5CFT4.Perturbative.QSCParameterGluingContinuity
import Mathlib.Topology.Order.Compact

/-! General compact family of actual continuous
gluing packets on a moving physical cut. This makes
the continuum selection argument available for the
infinite Laurent family, without any finite-degree
premise on its physical data. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Set
open AdS5CFT4.Perturbative.QSC.Gluing
open scoped ComplexConjugate

variable {E:Type*} [PseudoMetricSpace E] [CompactSpace E]

structure CutGlueFamily(E:Type*) [TopologicalSpace E] where
  g:E  →  ℝ
  gCont:Continuous g
  gPos:∀x,0<g x
  packet:∀x:E,CutGluePacket (g x)
  f1Cont:Continuous (fun q:E × ℝ => (packet q.1).f1 (2*g q.1*q.2))
  b1Cont:Continuous (fun q:E × ℝ => (packet q.1).b1 (2*g q.1*q.2))
  f2Cont:Continuous (fun q:E × ℝ => (packet q.1).f2 (2*g q.1*q.2))
  b2Cont:Continuous (fun q:E × ℝ => (packet q.1).b2 (2*g q.1*q.2))

def CutGlueFamily.A (T:CutGlueFamily E)(x:E):ℝ:=gluingA (T.g x) (T.packet x).f1 (T.packet x).f2
def CutGlueFamily.B (T:CutGlueFamily E)(x:E):ℂ:=gluingB (T.g x) (T.packet x).f1 (T.packet x).b1 (T.packet x).f2 (T.packet x).b2
def CutGlueFamily.C (T:CutGlueFamily E)(x:E):ℝ:=gluingC (T.g x) (T.packet x).b1 (T.packet x).b2

theorem CutGlueFamily.Acont(T:CutGlueFamily E):Continuous T.A:=by
  let f1:E  →  ℝ  →  ℂ:=fun x => (T.packet x).f1
  let f2:E  →  ℝ  →  ℂ:=fun x => (T.packet x).f2
  have A:Continuous (fun x => energy (T.g x) (f1 x)):=cut_energy_param T.g T.gCont T.gPos f1 T.f1Cont
  have B:Continuous (fun x => energy (T.g x) (f2 x)):=cut_energy_param T.g T.gCont T.gPos f2 T.f2Cont
  exact A.add B

theorem CutGlueFamily.Ccont(T:CutGlueFamily E):Continuous T.C:=by
  let b1:E  →  ℝ  →  ℂ:=fun x => (T.packet x).b1
  let b2:E  →  ℝ  →  ℂ:=fun x => (T.packet x).b2
  have A:Continuous (fun x => energy (T.g x) (b1 x)):=cut_energy_param T.g T.gCont T.gPos b1 T.b1Cont
  have B:Continuous (fun x => energy (T.g x) (b2 x)):=cut_energy_param T.g T.gCont T.gPos b2 T.b2Cont
  exact A.add B

theorem CutGlueFamily.Bcont(T:CutGlueFamily E):Continuous T.B:=by
  let f1:E  →  ℝ  →  ℂ:=fun x => (T.packet x).f1
  let f2:E  →  ℝ  →  ℂ:=fun x => (T.packet x).f2
  let b1:E  →  ℝ  →  ℂ:=fun x => (T.packet x).b1
  let b2:E  →  ℝ  →  ℂ:=fun x => (T.packet x).b2
  have A:Continuous (fun x => overlap (T.g x) (b1 x) (f1 x)):=
    cut_overlap_param T.g T.gCont T.gPos b1 f1 T.b1Cont T.f1Cont
  have B:Continuous (fun x => overlap (T.g x) (b2 x) (f2 x)):=
    cut_overlap_param T.g T.gCont T.gPos b2 f2 T.b2Cont T.f2Cont
  exact A.add B

theorem CutGlueFamily.alphaCont(T:CutGlueFamily E):Continuous (fun x => (T.packet x).alpha):=by
  have C:Continuous (fun x => (T.C x:ℂ)):=Complex.continuous_ofReal.comp T.Ccont
  have N:∀x,(T.C x:ℂ)≠0:=fun x => Complex.ofReal_ne_zero.mpr ((T.packet x).Cpositive (T.gPos x)).ne'
  exact T.Bcont.div C N

def CutGlueFamily.minLoss(T:CutGlueFamily E)(x:E):ℝ:=(T.packet x).loss (T.packet x).alpha

theorem CutGlueFamily.minLossCont(T:CutGlueFamily E):Continuous T.minLoss:=by
  let a:E  →  ℂ:=fun x => (T.packet x).alpha
  have aC:Continuous a:=T.alphaCont
  have J:Continuous (fun x => T.A x+normSq (a x)*T.C x-2*(conj (a x)*T.B x).re):=
    (T.Acont.add ((Complex.continuous_normSq.comp aC).mul T.Ccont)).sub
      (continuous_const.mul (Complex.continuous_re.comp ((Complex.continuous_conj.comp aC).mul T.Bcont)))
  convert J using 1
  funext x
  let P:=T.packet x
  exact gluingLoss_quad (T.g x) _ _ _ _ P.f1_cont P.b1_cont P.f2_cont P.b2_cont P.alpha

theorem CutGlueFamily.minLossNonneg(T:CutGlueFamily E)(x:E):0≤T.minLoss x:=(T.packet x).loss_nonneg _

theorem CutGlueFamily.min_attained(T:CutGlueFamily E)(N:Nonempty E):
    ∃x:E,∀y:E,T.minLoss x≤T.minLoss y:=by
  have U:(Set.univ:Set E).Nonempty:=by obtain ⟨x⟩:=N;exact ⟨x,Set.mem_univ _⟩
  obtain ⟨x,_,H⟩:=isCompact_univ.exists_isMinOn U T.minLossCont.continuousOn
  exact ⟨x,fun y => H (Set.mem_univ y)⟩

theorem CutGlueFamily.exact_min_zero(T:CutGlueFamily E)
    (H:∀ε:ℝ,0<ε → ∃x:E,T.minLoss x<ε):∃x:E,T.minLoss x=0:=by
  obtain ⟨x0,_⟩:=H 1 zero_lt_one
  obtain ⟨x,M⟩:=T.min_attained ⟨x0⟩
  refine ⟨x,le_antisymm ?_ (T.minLossNonneg x)⟩
  by_contra! L
  obtain ⟨y,Y⟩:=H (T.minLoss x) L
  exact (not_lt_of_ge (M y)) Y

#print axioms CutGlueFamily.minLossCont
#print axioms CutGlueFamily.exact_min_zero
end AdS5CFT4.Perturbative.QSC.MixedQ
