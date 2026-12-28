import AdS5CFT4.Gauge.RCurrentWeylAnomaly
import AdS5CFT4.Gauge.MagneticRWeights
import AdS5CFT4.Gauge.MagneticWallWard
/-! # Equal-Cartan magnetic trace: independent four-dimensional and bulk results
The same normalized diagonal charges used for the magnetic state enter actual
free scalar/Weyl Wick contractions. No assumption about the exact interacting
finite-rank path integral or bulk one-loop correction is inserted. -/
noncomputable section
namespace AdS5CFT4.Gauge.RDistribution
open AdS5CFT4.Protected.Witten AdS5CFT4.Protected.Witten.MaxwellSource AdS5CFT4.Protected.Witten.RCurrent
open MagneticLandau Real Filter
open scoped Topology
def anomalyF2 (C:ℝ):ℝ:= -(π^2*C/24)
def magneticDensity (C B:ℝ):ℝ:=anomalyF2 C*(2*B^2)

theorem RG (C:ℝ) (A:Idx→Test) (t:ℝ):
    HasDerivAt (fun s:ℝ=>W2 C (exp (-s)) A) (anomalyF2 C*squareF A) t:=by
  have E (s:ℝ):W2 C (exp (-s)) A=W2 C 1 A+s*(anomalyF2 C*squareF A):=by
    by_cases h:0≤s
    · have Q:=generating_shift C (exp_pos (-s)) (show exp (-s)≤1 from exp_le_one_iff.mpr (by linarith)) A
      rw [one_div,log_inv,log_exp] at Q;unfold anomalyF2;linear_combination Q
    · have Q:=generating_shift C zero_lt_one (show 1≤exp (-s) from one_le_exp_iff.mpr (by linarith)) A
      rw [div_one,log_exp] at Q;unfold anomalyF2;linear_combination -Q
  simp_rw [E];simpa using (((hasDerivAt_id t).mul_const (anomalyF2 C*squareF A)).const_add (W2 C 1 A))

def diagWick (n:ℕ) (x:E4) (i j:Idx):ℂ:=
  n*((∑_s:Fin 3,(qScalar^2:ℂ))*(scalarWick x i j:ℂ)+
    ((∑k:Idx,(spinCharge qScalar k)^2:ℝ):ℂ)*weylWick x i j)

theorem diag_free (n:ℕ) {x:E4} (h:x≠0) (i j:Idx):
    diagWick n x i j=(freeCJ n*twoPoint x 0 i j:ℝ):=by
  have hq:0<qScalar:=by unfold qScalar;positivity
  have q: (∑k:Idx,(spinCharge qScalar k)^2)=1:=(canonical_q hq).mpr rfl
  have v:3*qScalar^2=1:=by simpa only [index] using q
  have w: (∑_s:Fin 3,(qScalar^2:ℂ))=1:=by
    calc _ = (3:ℂ)*(qScalar:ℂ)^2:=by simp
         _ = ((3*qScalar^2:ℝ):ℂ):=by push_cast;rfl
         _ = 1:=by rw [v];norm_num
  rw [diagWick,q,w,scalar_current h,weyl_current h]
  unfold freeCJ;push_cast;ring

def bulkCJ (G:ℝ):ℝ:= (6/π^2)/(16*π*G)
theorem actual_bulk_current (G:ℝ) {u a:E4} (d:u≠a) (i j:Idx):
    Tendsto (fun z=>curl normC (VectorExchange.coord 0 a) i.succ (VectorExchange.coord z u) 0 j.succ/z/(16*π*G))
      (𝓝[>] (0:ℝ)) (𝓝 (bulkCJ G*twoPoint u a i j)):=by
  convert (canonical_two_point d i j).div_const (16*π*G) using 1
  unfold bulkCJ;congr 1;ring

theorem free_rate (n:ℕ) (B:ℝ):magneticDensity (freeCJ n) B= -(n:ℝ)*B^2/(16*π^2):=by
  unfold magneticDensity anomalyF2 freeCJ;field_simp [pi_ne_zero] <;>ring

theorem wall_rate {G B:ℝ} (b:B≠0) (ell κ:ℝ):∃w:ℝ,0<w ∧
    Tendsto (fun t=>MagneticWall.Flow.W B t/exp (2*t)) atTop (𝓝 w) ∧
    Tendsto (fun t=>(MagneticWall.Flow.cutoff B G ell κ t).trace) atTop (𝓝 (magneticDensity (bulkCJ G) (B/w))):=by
  obtain ⟨_,w,_,h,_,uv⟩:=MagneticWall.Flow.UV_normalizations b
  refine ⟨w,h,uv,?_⟩
  convert MagneticWall.Flow.magnetic_trace (G:=G) b h uv ell κ using 1
  unfold magneticDensity anomalyF2 bulkCJ;congr 1
  by_cases e:G=0
  · simp [e]
  · field_simp [pi_ne_zero,e,h.ne'] <;> ring
#print axioms RG
#print axioms diag_free
#print axioms actual_bulk_current
#print axioms wall_rate
end AdS5CFT4.Gauge.RDistribution
