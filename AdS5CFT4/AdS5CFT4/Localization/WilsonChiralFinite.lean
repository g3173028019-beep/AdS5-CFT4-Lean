import AdS5CFT4.Localization.ChiralQuadratic
import AdS5CFT4.Localization.ChiralCenterSource
import AdS5CFT4.Localization.ChiralRadialStein
import AdS5CFT4.Localization.DefectResponse
/-! # A genuinely mixed line–local connected observable, all finite ranks
Both insertions are under the same original Weyl integral. At charge two
the subtracted, unit-normalized Cartan square is precisely the sphere
Gram–Schmidt primary. Its identification with a flat-space half-BPS scalar
under the line insertion is the independent supersymmetric input. -/
open MeasureTheory Finset Real Filter Set
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.WilsonChiralFinite
open ChiralQuadratic ChiralCenterSource MassLinear MassRadius MassPairs

def b {N} (j : Fin N) (i : Fin N) : ℝ := singleSource j 1 i-1/N
theorem lin_b {N} (j : Fin N) (x : cartan N) : lin (b j) x=traceFree x j := by
  simp only [lin,b,sub_mul,sum_sub_distrib,singleSource,ite_mul,one_mul,zero_mul,sum_ite_eq',
    Finset.mem_univ,if_true,←Finset.mul_sum,traceFree]
  ring

theorem b_neutral {N} (n : 0<N) (j : Fin N) (t : ℝ) : ∑i,t*b j i=0 := by
  have Z : (N:ℝ)≠0 := by exact_mod_cast n.ne'
  simp only [←Finset.mul_sum,b,sum_sub_distrib,singleSource,sum_ite_eq',Finset.mem_univ,if_true,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul];field_simp;ring

theorem ward {N} (n : 0<N) (h : cartan N) (neutral : ∑i,h i=0) :
    ∫x,Q x-d N ∂tilted h=∫x,lin h x ∂tilted h := by
  have nR : 0<(N:ℝ) := by exact_mod_cast n
  have pos := MagneticPositivity.electric_positive h
  have V : (∫x,R x-lin h x ∂tilted h)=(N:ℝ)^2*sourceIntegral h := by
    rw [readout_base];exact ChiralRadialStein.genuine h
  have C := center_sq h neutral
  have iV : Integrable (fun x ↦R x-lin h x) (tilted h) := Integrable.of_integral_ne_zero (V ▸ (by positivity))
  have iC : Integrable (fun x ↦(traceX x)^2) (tilted h) := Integrable.of_integral_ne_zero (C ▸ (by positivity))
  have i1 : Integrable (fun _ : cartan N ↦ (1:ℝ)) (tilted h) :=
    Integrable.of_integral_ne_zero (by rw [m0];exact pos.ne')
  have E (x : cartan N) : Q x-d N = ((R x-lin h x)+lin h x)-(traceX x)^2/N-d N*1 := by
    rw [projected n];ring
  simp_rw [E]
  have plus : Integrable (fun x ↦(R x-lin h x)+lin h x) (tilted h) := iV.add (lin_int h h)
  have minus : Integrable (fun x ↦(R x-lin h x)+lin h x-(traceX x)^2/N) (tilted h) := plus.sub (iC.div_const (N:ℝ))
  rw [integral_sub minus (i1.const_mul (d N)),integral_sub plus (iC.div_const (N:ℝ)),integral_add iV (lin_int h h),
    integral_div,integral_const_mul,V,C,m0,d]
  field_simp;ring

def F {N} (j : Fin N) (t : ℝ) := sourceIntegral (fun i ↦t*b j i)
theorem source_read {N} (j : Fin N) (t : ℝ) :
    F j t=∫x,exp (t*traceFree x j) ∂weylMeasure N := by
  unfold F
  rw [←mgf_eq,ProbabilityTheory.mgf]
  simp_rw [lin_b]

theorem all_sources (N : ℕ) : wilsonSU N=(fun t ↦(∑j : Fin N,F j t)/(N*partition N)) := by
  funext t;simp only [wilsonSU,source_read,integral_weylMeasure]
theorem single {N} (n : 0<N) (j : Fin N) (t : ℝ) :
    (∫x,normal N x*exp (t*traceFree x j) ∂weylMeasure N)=t*deriv (F j) t/√(2*d N) := by
  let h := fun i ↦t*b j i
  have L (x : cartan N) : lin h x=t*lin (b j) x := by simp only [h,lin,Finset.mul_sum,mul_assoc]
  have M : (∫x,normal N x*exp (t*traceFree x j) ∂weylMeasure N) = ∫x,normal N x ∂tilted h := by
    rw [readout];congr 1;funext x;rw [L,lin_b];ring
  have H := tilt_has_deriv (b j) t
  change HasDerivAt (F j) (∫x,lin (b j) x ∂tilted h) t at H
  rw [M];unfold normal
  rw [integral_div,ward n h (b_neutral n j t)]
  simp_rw [L];rw [integral_const_mul,H.deriv]

def mixed (N : ℕ) (t : ℝ) := (∑j : Fin N,∫x,normal N x*exp (t*traceFree x j) ∂weylMeasure N)/(N*partition N)
def ratio (N : ℕ) (t : ℝ) := mixed N t/wilsonSU N t

theorem physical_covariance {N} (n : 0<N) (t : ℝ) :
    mixed N t=t*deriv (wilsonSU N) t/√(2*d N) := by
  have D : HasDerivAt (fun z ↦ ∑ j : Fin N,F j z) (∑j : Fin N,deriv (F j) t) t := by
    apply HasDerivAt.fun_sum;intro j _
    exact (tilt_has_deriv (b j) t).differentiableAt.hasDerivAt
  rw [all_sources,(D.div_const (N*partition N:ℝ)).deriv]
  simp only [mixed,single n,←sum_div,←Finset.mul_sum];ring

theorem positive {N} (n : 0<N) (t : ℝ) : 0<wilsonSU N t := by
  have z : 0<(N:ℝ) := by exact_mod_cast n
  rw [wilsonSU_factor N n,wilson_associated]
  positivity [assoc_positive n (sq_nonneg t)]

theorem relative {N} (n : 0<N) (t : ℝ) : ratio N t=t*deriv (fun s ↦log (wilsonSU N s)) t/√(2*d N) := by
  have D : DifferentiableAt ℝ (wilsonSU N) t := by
    rw [all_sources]
    apply DifferentiableAt.div_const
    apply DifferentiableAt.fun_sum;intro j _;exact (tilt_has_deriv (b j) t).differentiableAt
  rw [ratio,physical_covariance n,(D.hasDerivAt.log (positive n t).ne').deriv];ring

#print axioms physical_covariance
#print axioms relative
end AdS5CFT4.Localization.WilsonChiralFinite

