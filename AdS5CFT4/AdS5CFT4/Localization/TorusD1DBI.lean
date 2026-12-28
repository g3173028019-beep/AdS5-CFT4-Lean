import AdS5CFT4.Localization.TorusReduction
/-! # Independent D1 Dirac–Born–Infeld kinetic endpoint
With a finite set of transverse spacetime gradients in the flat
string-frame metric, expand the literal induced 2×2 worldsheet
Gram at small derivatives. The physical D1 tension is a supplied
type-II D-brane input; the quadratic result follows from exact
determinant and a rationalized square-root limit, not an assumed
kinetic sigma-model. -/
open Real Matrix Finset Filter
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.TorusReduction

def transverseSq{I:Type*}[Fintype I](u:I→ℝ):ℝ:=∑i,(u i)^2
def transversePair{I:Type*}[Fintype I](u v:I→ℝ):ℝ:=∑i,u i*v i

def inducedD1{I:Type*}[Fintype I](u v:I→ℝ)(ε:ℝ):M2:=
  !![-1+ε^2*transverseSq u,ε^2*transversePair u v;
      ε^2*transversePair u v,1+ε^2*transverseSq v]

theorem actual_D1_det{I:Type*}[Fintype I](u v:I→ℝ)(ε:ℝ):
    -(inducedD1 u v ε).det=1+ε^2*(transverseSq v-transverseSq u)+
      ε^4*((transversePair u v)^2-transverseSq u*transverseSq v):=by
  rw [Matrix.det_fin_two]
  simp [inducedD1];ring

def d1Tension(gs α:ℝ):ℝ:=1/(2*π*gs*α)
def d1Excess{I:Type*}[Fintype I](gs α:ℝ)(u v:I→ℝ)(ε:ℝ):ℝ:=
  d1Tension gs α*(1-sqrt (-(inducedD1 u v ε).det))

theorem actual_D1_kinetic{I:Type*}[Fintype I](gs α:ℝ)(u v:I→ℝ):
    Tendsto (fun ε:ℝ↦d1Excess gs α u v ε/ε^2) (𝓝[≠] 0)
      (𝓝 (d1Tension gs α/2*(transverseSq u-transverseSq v))):=by
  let D:ℝ→ℝ:=fun ε↦1+ε^2*(transverseSq v-transverseSq u)+
      ε^4*((transversePair u v)^2-transverseSq u*transverseSq v)
  have C:Continuous D:=by unfold D;fun_prop
  have H:D 0=1:=by simp [D]
  have L:Tendsto D (𝓝[≠] 0) (𝓝 1):=H ▸ C.continuousAt.continuousWithinAt
  have S:=L.sqrt
  rw [sqrt_one] at S
  have P:Tendsto (fun ε:ℝ↦transverseSq u-transverseSq v-
    ε^2*((transversePair u v)^2-transverseSq u*transverseSq v)) (𝓝[≠] 0)
    (𝓝 (transverseSq u-transverseSq v)):=by
    have E:Continuous (fun ε:ℝ↦transverseSq u-transverseSq v-
      ε^2*((transversePair u v)^2-transverseSq u*transverseSq v)):=by fun_prop
    have Z:ContinuousAt (fun ε:ℝ↦transverseSq u-transverseSq v-
      ε^2*((transversePair u v)^2-transverseSq u*transverseSq v)) 0:=E.continuousAt
    simpa only [zero_pow (by norm_num:2≠0),zero_mul,sub_zero] using
      Z.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[≠](0:ℝ) ≤ 𝓝 0)
  have Q:=((P.div (S.const_add 1) (by norm_num:1+1≠(0:ℝ)))).const_mul (d1Tension gs α)
  convert Q.congr' ?_ using 1
  · congr 1;ring
  · filter_upwards [self_mem_nhdsWithin,L.eventually (Ioi_mem_nhds (by norm_num:(0:ℝ)<1))] with ε E F
    have E0:ε≠0:=E
    change 0<D ε at F
    have J:1+sqrt (D ε)≠0:=by positivity
    have K:(1-sqrt (D ε))*(1+sqrt (D ε))=1-D ε:=by
      rw [show (1-sqrt (D ε))*(1+sqrt (D ε))=1-(sqrt (D ε))^2 by ring,sq_sqrt F.le]
    change d1Tension gs α*(_/(1+sqrt (D ε)))=d1Excess gs α u v ε/ε^2
    rw [d1Excess,actual_D1_det]
    change _=d1Tension gs α*(1-sqrt (D ε))/ε^2
    have R:(1-sqrt (D ε))/ε^2=
        (transverseSq u-transverseSq v-ε^2*((transversePair u v)^2-transverseSq u*transverseSq v))/(1+sqrt (D ε)):=by
      apply (div_eq_div_iff (pow_ne_zero _ E0) J).2
      rw [K]
      unfold D
      ring
    rw [mul_div_assoc,R]

#print axioms actual_D1_det
#print axioms actual_D1_kinetic
end AdS5CFT4.Localization.TorusReduction
