import AdS5CFT4.SUSY.TwistSpatialKK
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
/-! Spatial supersymmetric compactification, literal quadratic fluctuation
eigenvalues with arbitrary commuting color holonomy. The heat trace is a
real, absolutely convergent sum over all integer modes. At the special
R shift, physical boson and fermion spectra cancel in the parity-even
determinant at each proper time and momentum. Gauge-fixing/ghost reduction
to the two physical vector polarizations is the stated free quadratic
input; no all-loop holonomy potential claim. -/
noncomputable section
open Real Matrix BigOperators
namespace AdS5CFT4.SUSY.SpatialTwist
abbrev CN(N:ℕ):=Matrix (Fin N) (Fin N) ℂ
def cartan{N:ℕ}(u:Fin N→ℝ):CN N:=Matrix.diagonal (fun i=>(u i:ℂ))
def colorShift{N:ℕ}(u:Fin N→ℝ)(i j:Fin N):ℝ:=u i-u j
/-- The actual covariant Fourier color component carries the difference
of two eigenangles, not a trace-averaged Wilson line. -/
theorem root_component{N:ℕ}(u:Fin N→ℝ)(X:CN N)(i j:Fin N):
 (cartan u*X-X*cartan u) i j=(colorShift u i j:ℝ)*X i j:=by
 simp [cartan,colorShift,Matrix.sub_apply,Matrix.diagonal_mul,Matrix.mul_diagonal]
 ring
def mColor(R Q q d:ℝ)(n:ℤ)(σ:ℝ):ℝ:=mass R Q q n σ+d/R
def colorCov(R Q q d:ℝ)(n:ℤ)(σ t:ℝ):ℂ:=
 covKK R Q q n σ t+Complex.I*(d/R:ℝ)*waveKK n σ t
theorem covColor_actual(R Q q d:ℝ)(n:ℤ)(σ t:ℝ):
 colorCov R Q q d n σ t=Complex.I*(mColor R Q q d n σ:ℝ)*waveKK n σ t:=by
 rw [colorCov,cov_actual,mColor]
 push_cast
 ring
def heatTerm(s a:ℝ)(n:ℤ):ℝ:=exp (-s*((n:ℝ)+a)^2)
def heat(s a:ℝ):ℝ:=∑'n:ℤ,heatTerm s a n
lemma heat_nat_summable{a s:ℝ}(hs:0<s):Summable (fun n:ℕ=>exp (-s*((n:ℝ)+a)^2)):=by
 obtain ⟨K,hK⟩:=exists_nat_ge (1-a)
 apply (summable_nat_add_iff K).mp
 have H:Summable (fun n:ℕ=>exp (-s*((n:ℝ)+(K:ℝ)+a)^2)):=by
  apply Real.summable_exp_nat_mul_of_ge (neg_lt_zero.mpr hs)
  intro n
  have N:0≤(n:ℝ):=by positivity
  have A:1≤(K:ℝ)+a:=by linarith
  have B:0≤(n:ℝ)+(K:ℝ)+a-1:=by linarith
  nlinarith [sq_nonneg ((n:ℝ)+(K:ℝ)+a-1)]
 simpa [Nat.cast_add] using H
theorem heat_summable{a s:ℝ}(hs:0<s):Summable (heatTerm s a):=by
 apply Summable.of_nat_of_neg_add_one
 · simpa [heatTerm] using heat_nat_summable (a:=a) hs
 · convert heat_nat_summable (a:=1-a) hs using 1
   ext n
   unfold heatTerm
   push_cast
   rw [show -(↑n+1:ℝ)+a= -((n:ℝ)+(1-a)) by ring,neg_sq]
theorem heat_reindex(s a:ℝ)(k:ℤ):heat s (a+(k:ℝ))=heat s a:=by
 unfold heat
 rw [←(Equiv.addRight k).tsum_eq (heatTerm s a)]
 congr 1
 ext n
 change exp (-s*((n:ℝ)+(a+(k:ℝ)))^2)=exp (-s*(((n+k:ℤ):ℝ)+a)^2)
 push_cast
 ring_nf
def massHeat(R T k2 q d:ℝ)(σ:ℝ):ℝ:=
 ∑'n:ℤ,exp (-T*(k2+(mColor R (1/(3*R)) q d n σ)^2))
theorem massColor_true{R:ℝ}(hR:0<R)(q d:ℝ)(n:ℤ)(σ:ℝ):
 mColor R (1/(3*R)) q d n σ=((n:ℝ)+(σ-q/3+d))/R:=by
 unfold mColor mass
 field_simp [hR.ne'] <;>ring
lemma massHeat_term{R:ℝ}(hR:0<R)(T k2 q d:ℝ)(σ:ℝ)(n:ℤ):
 exp (-T*(k2+(mColor R (1/(3*R)) q d n σ)^2))=
 exp (-T*k2)*heatTerm (T/R^2) (σ-q/3+d) n:=by
 rw [massColor_true hR,heatTerm,←Real.exp_add]
 congr 1
 field_simp [hR.ne'] <;>ring
theorem massHeat_read{R:ℝ}(hR:0<R)(T k2 q d:ℝ)(σ:ℝ):
 massHeat R T k2 q d σ=exp (-T*k2)*heat (T/R^2) (σ-q/3+d):=by
 unfold massHeat heat
 simp_rw [massHeat_term hR]
 rw [tsum_mul_left]
theorem massHeat_summable{R T:ℝ}(hR:0<R)(hT:0<T)(k2 q d σ:ℝ):
 Summable (fun n:ℤ=>exp (-T*(k2+(mColor R (1/(3*R)) q d n σ)^2))):=by
 simp_rw [massHeat_term hR]
 exact (heat_summable (show 0<T/R^2 by positivity)).mul_left _
/-- Two polarizations for the vector multiplet and two real
degrees for each of three complex-scalar/chiral pairs. Squared
Weyl kinetic operator and boson determinant are paired only in
their absolute/parity-even part. -/
def evenPair(R T k2 d:ℝ):ℝ:=
 2*massHeat R T k2 0 d 0-2*massHeat R T k2 (3/2) d (1/2)
 +6*massHeat R T k2 1 d 0-6*massHeat R T k2 (-1/2) d (1/2)
theorem exact_even_cancel{R:ℝ}(hR:0<R)(T k2 d:ℝ):evenPair R T k2 d=0:=by
 unfold evenPair
 simp_rw [massHeat_read hR]
 have A:((0:ℝ)-0/3+d)=1/2-(3/2)/3+d:=by ring
 have B:(1/2-(-1/2)/3+d:ℝ)=0-1/3+d+(1:ℤ):=by push_cast;ring
 rw [A,B,heat_reindex]
 ring
/-- Genuine finite-rank traces over all matrix color components.
The single decoupled center contributes the same zero, so SU(N)
subtracting it preserves cancellation for any Cartan angles. -/
def adjHeat{N:ℕ}(R T k2:ℝ)(u:Fin N→ℝ):ℝ:=
 (∑i:Fin N,∑j:Fin N,evenPair R T k2 (colorShift u i j))-evenPair R T k2 0
theorem SU_cancel{N:ℕ}{R:ℝ}(hR:0<R)(T k2:ℝ)(u:Fin N→ℝ):
 adjHeat R T k2 u=0:=by
 simp [adjHeat,exact_even_cancel hR]
#print axioms root_component
#print axioms covColor_actual
#print axioms heat_summable
#print axioms massHeat_summable
#print axioms exact_even_cancel
#print axioms SU_cancel
end AdS5CFT4.SUSY.SpatialTwist
