import AdS5CFT4.Perturbative.QSCAnalyticExactSelection
import Mathlib.Topology.MetricSpace.PiNat

/-! An actual compact infinite coefficient box. The
countable product metric is the genuine product topology
(geometrically weighted coordinate distances), not an
unjustified compactness assertion in a strong l1 norm.
A common summable radius envelope will upgrade this
coordinate topology to physical Laurent continuity. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Set Metric Filter
open scoped Topology PiCountable

abbrev CoeffIndex:=Fin 4 × ℕ
abbrev CoeffBox(M:ℕ  →  ℝ)(j:CoeffIndex):Type:=↥(closedBall (0:ℂ) (M j.2))
abbrev AllCoeffBox(M:ℕ  →  ℝ):Type:=(j:CoeffIndex)  →  CoeffBox M j

instance (M:ℕ  →  ℝ)(j:CoeffIndex):CompactSpace (CoeffBox M j):=isCompact_iff_compactSpace.mp (isCompact_closedBall (0:ℂ) (M j.2))

abbrev KonishiCoeffBox(glo ghi dlo dhi:ℝ)(M:ℕ  →  ℝ):Type:=
  ↥(Icc glo ghi) × (↥(Icc dlo dhi) × AllCoeffBox M)

instance (glo ghi dlo dhi:ℝ)(M:ℕ  →  ℝ):CompactSpace (KonishiCoeffBox glo ghi dlo dhi M):=by
  letI : CompactSpace (↥(Icc glo ghi)):=isCompact_iff_compactSpace.mp isCompact_Icc
  letI : CompactSpace (↥(Icc dlo dhi)):=isCompact_iff_compactSpace.mp isCompact_Icc
  infer_instance

variable {glo ghi dlo dhi:ℝ}{M:ℕ  →  ℝ}

abbrev KonishiCoeffBox.g (p:KonishiCoeffBox glo ghi dlo dhi M):ℝ:=(p.1:ℝ)
abbrev KonishiCoeffBox.d (p:KonishiCoeffBox glo ghi dlo dhi M):ℝ:=(p.2.1:ℝ)
abbrev KonishiCoeffBox.c (p:KonishiCoeffBox glo ghi dlo dhi M)(a:Fin 4)(n:ℕ):ℂ:=(p.2.2 (a,n):ℂ)

theorem coeff_box_g_cont:Continuous (fun p:KonishiCoeffBox glo ghi dlo dhi M => p.g):=
  continuous_subtype_val.comp continuous_fst

theorem coeff_box_d_cont:Continuous (fun p:KonishiCoeffBox glo ghi dlo dhi M => p.d):=
  continuous_subtype_val.comp continuous_snd.fst

theorem coeff_box_c_cont(a:Fin 4)(n:ℕ):
    Continuous (fun p:KonishiCoeffBox glo ghi dlo dhi M  =>  p.c a n):=
  continuous_subtype_val.comp ((continuous_apply (a,n)).comp continuous_snd.snd)

theorem coeff_box_g_pos(g0:0<glo)(p:KonishiCoeffBox glo ghi dlo dhi M):0<p.g:=g0.trans_le p.1.property.1
theorem coeff_box_d_low(d0:4<dlo)(p:KonishiCoeffBox glo ghi dlo dhi M):4<p.d:=d0.trans_le p.2.1.property.1
theorem coeff_box_d_high(d0:dhi<5)(p:KonishiCoeffBox glo ghi dlo dhi M):p.d<5:=p.2.1.property.2.trans_lt d0
theorem coeff_box_c_bound(p:KonishiCoeffBox glo ghi dlo dhi M)(a:Fin 4)(n:ℕ):‖p.c a n‖≤M n:=by
  have Q:(p.2.2 (a,n):ℂ)∈closedBall 0 (M n):=(p.2.2 (a,n)).property
  rw [mem_closedBall,dist_eq_norm,sub_zero] at Q
  exact Q

def zeroCoeff(M:ℕ  →  ℝ)(N:∀n,0≤M n)(j:CoeffIndex):CoeffBox M j:=
  ⟨0,by simpa using N j.2⟩

theorem coeff_box_nonempty(G:glo≤ghi)(D:dlo≤dhi)(N:∀n,0≤M n):Nonempty (KonishiCoeffBox glo ghi dlo dhi M):=
  ⟨(⟨glo,left_mem_Icc.mpr G⟩,⟨dlo,left_mem_Icc.mpr D⟩,zeroCoeff M N)⟩

def coeffTruncate(N:∀n,0≤M n)(L:ℕ)(p:KonishiCoeffBox glo ghi dlo dhi M):KonishiCoeffBox glo ghi dlo dhi M:=
  (p.1,p.2.1,fun j  =>  if j.2<L then p.2.2 j else zeroCoeff M N j)

theorem coeff_truncate_g(N:∀n,0≤M n)(L:ℕ)(p:KonishiCoeffBox glo ghi dlo dhi M):
    (coeffTruncate N L p).g=p.g:=rfl
theorem coeff_truncate_d(N:∀n,0≤M n)(L:ℕ)(p:KonishiCoeffBox glo ghi dlo dhi M):
    (coeffTruncate N L p).d=p.d:=rfl
theorem coeff_truncate_c(N:∀n,0≤M n)(L:ℕ)(p:KonishiCoeffBox glo ghi dlo dhi M)(a:Fin 4)(n:ℕ):
    (coeffTruncate N L p).c a n=if n<L then p.c a n else 0:=by
  change ((if n<L then p.2.2 (a,n) else zeroCoeff M N (a,n)):CoeffBox M (a,n)).val=_
  by_cases H:n<L <;>simp [H,zeroCoeff,KonishiCoeffBox.c]

theorem coeff_truncate_cont(N:∀n,0≤M n)(L:ℕ):
    Continuous (fun p:KonishiCoeffBox glo ghi dlo dhi M => coeffTruncate N L p):=by
  have C:Continuous (fun p:KonishiCoeffBox glo ghi dlo dhi M  =>  fun j:CoeffIndex  =>  if j.2<L then p.2.2 j else zeroCoeff M N j):=by
    apply continuous_pi
    intro j
    by_cases J:j.2<L
    · have C:Continuous (fun p:KonishiCoeffBox glo ghi dlo dhi M=>p.2.2 j):=(continuous_apply j).comp continuous_snd.snd
      simpa [J] using C
    · simpa [J] using (continuous_const : Continuous (fun _:KonishiCoeffBox glo ghi dlo dhi M  =>  zeroCoeff M N j))
  exact continuous_fst.prodMk (continuous_snd.fst.prodMk C)

theorem coeff_truncate_tendsto(N:∀n,0≤M n)(p:KonishiCoeffBox glo ghi dlo dhi M):
    Tendsto (fun L:ℕ  =>  coeffTruncate N L p) atTop (𝓝 p):=by
  have C:Tendsto (fun L:ℕ  =>  fun j:CoeffIndex  =>  if j.2<L then p.2.2 j else zeroCoeff M N j) atTop (𝓝 p.2.2):=by
    apply tendsto_pi_nhds.mpr
    intro j
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop j.2] with L H
    simp [H]
  have A:Tendsto (fun _:ℕ => p.1) atTop (𝓝 p.1):=tendsto_const_nhds
  have B:Tendsto (fun _:ℕ => p.2.1) atTop (𝓝 p.2.1):=tendsto_const_nhds
  exact A.prodMk_nhds (B.prodMk_nhds C)

theorem coeff_truncate_idempotent(N:∀n,0≤M n)(L:ℕ)(p:KonishiCoeffBox glo ghi dlo dhi M):
    coeffTruncate N L (coeffTruncate N L p)=coeffTruncate N L p:=by
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · rfl
    · funext j
      change (if j.2<L then (if j.2<L then p.2.2 j else zeroCoeff M N j) else zeroCoeff M N j)=_
      by_cases J:j.2<L <;>simp [J,coeffTruncate]

#print axioms coeff_truncate_tendsto
#print axioms coeff_truncate_cont
#print axioms coeff_box_nonempty
end AdS5CFT4.Perturbative.QSC.MixedQ
