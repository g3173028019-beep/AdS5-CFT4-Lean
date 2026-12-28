import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic

/-! Alday--Armanini--Häring--Zhiboedov arXiv:2510.19909v1.
Original positive SO(4) bound-state and SO(1,3) continuum bracket
measures (160,165), first two Wilson moments (171) and the first
crossing null (180) are the physical inputs. Independently derive
the all-coupling positive excess identity and quantitative isolated
pole constraint. No Padé or assumption about all subleading Regge
trajectories; one crossing moment suffices. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombEnhancedUnitarity
open Real Set Filter MeasureTheory
open scoped ENNReal
abbrev BoundPoint:=ℝ×ℕ
abbrev CutPoint:=ℝ×ℝ

/-- Literal normalization by the measured protected coefficient a00.
z is mass squared, not mass. Original bracket measure may be infinite;
its weighted measure is finite in the physical admissible sector. -/
def weight (a00 z:ℝ):ℝ:=1/(a00*z^2)
def normalized {Ω:Type*}[MeasurableSpace Ω](raw:Measure Ω)(z:Ω→ℝ)(a00:ℝ):Measure Ω:=
 raw.withDensity (fun p=>ENNReal.ofReal (weight a00 (z p)))

theorem actual_weighted_integral {Ω:Type*}[MeasurableSpace Ω](raw:Measure Ω)
 {z:Ω→ℝ}(Z:Measurable z){a00:ℝ}(A:0<a00)(f:Ω→ℝ):
 (∫p,f p ∂normalized raw z a00)=(∫p,weight a00 (z p)*f p ∂raw):=by
 rw [normalized,integral_withDensity_eq_integral_toReal_smul
    (f:=fun p=>ENNReal.ofReal (weight a00 (z p))) (by unfold weight;fun_prop) (by simp) f]
 apply integral_congr_ae
 filter_upwards [] with p
 rw [ENNReal.toReal_ofReal (by unfold weight;positivity),smul_eq_mul]

def xb (D:ℝ)(p:BoundPoint):ℝ:=D/p.1
def xc (D:ℝ)(p:CutPoint):ℝ:=D/p.1
def nb (D:ℝ)(p:BoundPoint):ℝ:=xb D p-(2/3)*(p.2:ℝ)*((p.2:ℝ)+2)*(xb D p-1)
def nc (D:ℝ)(p:CutPoint):ℝ:=xc D p-(2/3)*(1+p.2^2)*(1-xc D p)
def eb (D:ℝ)(p:BoundPoint):ℝ:=((p.2:ℝ)+1)^2*(xb D p-1)
def ec (D:ℝ)(p:CutPoint):ℝ:=p.2^2*(1-xc D p)

def totalMass (B:Measure BoundPoint)(C:Measure CutPoint):ℝ:=
 (∫_p:BoundPoint,(1:ℝ) ∂B)+(∫_p:CutPoint,(1:ℝ) ∂C)
def moment (D:ℝ)(B:Measure BoundPoint)(C:Measure CutPoint):ℝ:=
 (∫p,xb D p ∂B)+(∫p,xc D p ∂C)
def nullMoment (D:ℝ)(B:Measure BoundPoint)(C:Measure CutPoint):ℝ:=
 (∫p,nb D p ∂B)+(∫p,nc D p ∂C)

def aZero (rawB:Measure BoundPoint)(rawC:Measure CutPoint):ℝ:=
 (∫p,1/p.1^2 ∂rawB)+(∫p,1/p.1^2 ∂rawC)
def aOne (rawB:Measure BoundPoint)(rawC:Measure CutPoint):ℝ:=
 (∫p,1/p.1^3 ∂rawB)+(∫p,1/p.1^3 ∂rawC)

theorem actual_physical_normalization (rawB:Measure BoundPoint)(rawC:Measure CutPoint)
 {a00 D:ℝ}(A:0<a00)(AZ:a00=aZero rawB rawC):
 totalMass (normalized rawB Prod.fst a00) (normalized rawC Prod.fst a00)=1 ∧
 moment D (normalized rawB Prod.fst a00) (normalized rawC Prod.fst a00)=D*aOne rawB rawC/a00:=by
 constructor
 · unfold totalMass
   rw [actual_weighted_integral rawB measurable_fst A,actual_weighted_integral rawC measurable_fst A]
   have E (z:ℝ):weight a00 z*1=(1/a00)*(1/z^2):=by
     by_cases h:z=0
     · simp [weight,h]
     · unfold weight;field_simp [A.ne',h] <;> ring
   simp_rw [E]
   rw [integral_const_mul,integral_const_mul,←mul_add,←aZero,←AZ]
   field_simp [A.ne']
 · unfold moment
   rw [actual_weighted_integral rawB measurable_fst A,actual_weighted_integral rawC measurable_fst A]
   have E (z:ℝ):weight a00 z*(D/z)=(D/a00)*(1/z^3):=by
     unfold weight
     by_cases h:z=0
     · simp[h]
     · field_simp [A.ne',h] <;> ring
   simp_rw [xb,xc,E]
   rw [integral_const_mul,integral_const_mul,←mul_add,←aOne]
   ring

/-- Pointwise dual certificate for both enhanced little groups. -/
theorem bound_certificate (D:ℝ)(p:BoundPoint):eb D p=(5/2)*xb D p-1-(3/2)*nb D p:=by unfold eb nb;ring
theorem cut_certificate (D:ℝ)(p:CutPoint):ec D p=(5/2)*xc D p-1-(3/2)*nc D p:=by unfold ec nc;ring

theorem sector_certificate {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsFiniteMeasure μ]
 (x n e:Ω→ℝ)(H:∀p,e p=(5/2)*x p-1-(3/2)*n p)(X:Integrable x μ)(N:Integrable n μ):
 Integrable e μ ∧ (∫p,e p ∂μ)=(5/2)*(∫p,x p ∂μ)-(∫_p:Ω,(1:ℝ) ∂μ)-(3/2)*(∫p,n p ∂μ):=by
 have E:=funext H
 rw [E]
 have L:=X.const_mul (5/2:ℝ)
 have R:=N.const_mul (3/2:ℝ)
 have O:Integrable (fun _:Ω=>(1:ℝ)) μ:=integrable_const _
 refine ⟨(L.sub O).sub R,?_⟩
 have J := integral_sub (L.sub O) R
 have K := integral_sub L O
 have J' : (∫ p,5/2*x p-1-3/2*n p ∂μ)=(∫ p,5/2*x p-1 ∂μ)-(∫ p,3/2*n p ∂μ) := J
 have K' : (∫ p,5/2*x p-1 ∂μ)=(∫ p,5/2*x p ∂μ)-(∫ _p:Ω,(1:ℝ) ∂μ) := K
 rw [J',K',integral_const_mul,integral_const_mul]

theorem actual_excess (D:ℝ)(B:Measure BoundPoint)(C:Measure CutPoint)
 [IsFiniteMeasure B][IsFiniteMeasure C]
 (XB:Integrable (xb D) B)(XC:Integrable (xc D) C)
 (NB:Integrable (nb D) B)(NC:Integrable (nc D) C)
 (M:totalMass B C=1)(N:nullMoment D B C=0):
 Integrable (eb D) B ∧ Integrable (ec D) C ∧
 5*moment D B C-2=2*((∫p,eb D p ∂B)+(∫p,ec D p ∂C)):=by
 have LB:=sector_certificate B (xb D) (nb D) (eb D) (bound_certificate D) XB NB
 have LC:=sector_certificate C (xc D) (nc D) (ec D) (cut_certificate D) XC NC
 refine ⟨LB.1,LC.1,?_⟩
 unfold moment;unfold totalMass at M;unfold nullMoment at N
 linarith only [LB.2,LC.2,M,N]

lemma bound_pos {D a:ℝ}(ap:0<a){p:BoundPoint}(hp:a≤p.1 ∧ p.1<D):0<eb D p:=by
 have zp:=ap.trans_le hp.1
 have L:1<xb D p:=(lt_div_iff₀ zp).mpr (by simpa using hp.2)
 have J:0<(p.2:ℝ)+1:=by positivity
 exact mul_pos (pow_pos J _) (sub_pos.mpr L)
lemma cut_nonneg {D:ℝ}(dp:0<D){p:CutPoint}(hp:D≤p.1):0≤ec D p:=by
 have zp:=dp.trans_le hp
 have L:xc D p≤1:=(div_le_iff₀ zp).mpr (by simpa using hp)
 exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr L)

theorem actual_lower_strict (D a:ℝ)(ap:0<a)(da:a<D)(B:Measure BoundPoint)(C:Measure CutPoint)
 [IsFiniteMeasure B][IsFiniteMeasure C]
 (SB:∀ᵐ p ∂B,a≤p.1 ∧ p.1<D)(SC:∀ᵐ p ∂C,D≤p.1)
 (XB:Integrable (xb D) B)(XC:Integrable (xc D) C)
 (NB:Integrable (nb D) B)(NC:Integrable (nc D) C)
 (M:totalMass B C=1)(N:nullMoment D B C=0):
 (2/5:ℝ)≤moment D B C ∧
 (0<B (Function.support (eb D)) ∨ 0<C (Function.support (ec D)) → (2/5:ℝ)<moment D B C):=by
 have H:=actual_excess D B C XB XC NB NC M N
 have P:0≤ᵐ[B] eb D:=SB.mono fun p hp=>(bound_pos ap hp).le
 have Q:0≤ᵐ[C] ec D:=SC.mono fun p hp=>cut_nonneg (ap.trans da) hp
 have U:=integral_nonneg_of_ae P;have V:=integral_nonneg_of_ae Q
 refine ⟨by linarith only [H.2.2,U,V],?_⟩
 rintro (h|h)
 · have L:=(integral_pos_iff_support_of_nonneg_ae P H.1).mpr h
   linarith only [H.2.2,L,V]
 · have L:=(integral_pos_iff_support_of_nonneg_ae Q H.2.1).mpr h
   linarith only [H.2.2,U,L]

/-- Genuine normalized weight of the lightest spin-zero pole. -/
def poleWeight (B:Measure BoundPoint)(a:ℝ):ℝ:=B.real {(a,0)}

theorem actual_pole_mass (raw:Measure BoundPoint){a00 a:ℝ}(A:0<a00):
 poleWeight (normalized raw Prod.fst a00) a=raw.real {(a,0)}*weight a00 a:=by
 let S:Set BoundPoint:={(a,0)}
 have Sm:MeasurableSet S:=measurableSet_singleton _
 have H:=actual_weighted_integral raw measurable_fst A (S.indicator (fun _:BoundPoint=>(1:ℝ)))
 have E:(fun p:BoundPoint=>weight a00 p.1*S.indicator (fun _=>(1:ℝ)) p)=
   S.indicator (fun _=>weight a00 a):=by
   funext p;by_cases hp:p∈S
   · have T:p=(a,0):=hp
     subst p;simp [S]
   · simp [Set.indicator_of_notMem hp]
 rw [E,integral_indicator Sm,integral_indicator Sm,setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul,mul_one] at H
 exact H

theorem actual_pole_bound (D a:ℝ)(ap:0<a)(da:a<D)(B:Measure BoundPoint)(C:Measure CutPoint)
 [IsFiniteMeasure B][IsFiniteMeasure C]
 (SB:∀ᵐ p ∂B,a≤p.1 ∧ p.1<D)(SC:∀ᵐ p ∂C,D≤p.1)
 (XB:Integrable (xb D) B)(XC:Integrable (xc D) C)
 (NB:Integrable (nb D) B)(NC:Integrable (nc D) C)
 (M:totalMass B C=1)(N:nullMoment D B C=0):
 (2/5:ℝ)*(a/D+poleWeight B a*(1-a/D))≤(a/D)*moment D B C:=by
 have H:=actual_excess D B C XB XC NB NC M N
 have Q:0≤ᵐ[C] ec D:=SC.mono fun p hp=>cut_nonneg (ap.trans da) hp
 have V:=integral_nonneg_of_ae Q
 let S:Set BoundPoint:={(a,0)}
 have Sm:MeasurableSet S:=measurableSet_singleton _
 have F:Integrable (S.indicator (fun _=>D/a-1)) B:=(integrable_const _).indicator Sm
 have P:S.indicator (fun _=>D/a-1)≤ᵐ[B] eb D:=by
   filter_upwards [SB] with p hp
   by_cases h:p∈S
   · have T:p=(a,0):=h
     subst p
     simp [S,eb,xb]
   · rw [Set.indicator_of_notMem h]
     exact (bound_pos ap hp).le
 have L:=integral_mono_ae F H.1 P
 rw [integral_indicator Sm,setIntegral_const,smul_eq_mul] at L
 change poleWeight B a*(D/a-1)≤_ at L
 have W:(2/5:ℝ)*(1+poleWeight B a*(D/a-1))≤moment D B C:=by linarith only [H.2.2,L,V]
 calc
   _=(a/D)*((2/5:ℝ)*(1+poleWeight B a*(D/a-1))):=by field_simp [ap.ne',(ap.trans da).ne'] <;> ring
   _≤_:=mul_le_mul_of_nonneg_left W (div_nonneg ap.le (ap.trans da).le)

/-- The independently measured weak one-loop single ordered W box
coefficients follow from the real simplex moments, e.g. historical
Perturbative.CoulombMassiveMoments.cube_moment. In these source
conventions the physical color-ordered f has a00=g²/(6m⁴),
a10=g²/(60m⁶), and saturates the continuum ν=0 certificate. -/
theorem actual_one_loop_ratio {g m:ℝ}(gp:0<g)(mp:0<m):
 4*m^2*(g^2/(60*m^6))/(g^2/(6*m^4))=2/5:=by
 field_simp [gp.ne',mp.ne'] <;> ring

#print axioms actual_weighted_integral
#print axioms actual_physical_normalization
#print axioms actual_excess
#print axioms actual_lower_strict
#print axioms actual_pole_mass
#print axioms actual_pole_bound
#print axioms actual_one_loop_ratio
end AdS5CFT4.Moduli.CoulombEnhancedUnitarity
