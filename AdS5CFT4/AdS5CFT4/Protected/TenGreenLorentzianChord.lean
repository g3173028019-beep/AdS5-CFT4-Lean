import AdS5CFT4.Protected.TenGreenLorentzianJump
import AdS5CFT4.Protected.TenGreenProductTower
/-! Actual Lorentzian chord of the original ten-dimensional product
coordinates and source normalization. Only the chosen Poincare chart
and its conformally flat signature are used. The normal-coordinate
regulator q+iε is distinguished from a global time vacuum prescription. -/
noncomputable section
namespace AdS5CFT4.Protected.TenGreen.Lorentzian
open Real Complex Filter MeasureTheory Set Function Matrix Finset
open AdS5CFT4.Protected.Witten AdS5CFT4.Localization AdS5CFT4.Moduli
open DInstantonCoordinates DInstantonProduct DInstantonLaplacian
open scoped Topology BigOperators

def timeIx:I:=Sum.inl 0
def flatEta:I→ℝ:=fun j=>if j=timeIx then -1 else 1
def lorentzMetric(x:X):Matrix I I ℝ:=Matrix.diagonal (fun j=>flatEta j/s x)
def lorentzChord(a x:X):ℝ:=form flatEta (fun j=>x j-a j)

/-- The Lorentzian continuation of the genuine original conformal
metric changes precisely the timelike component. -/
theorem metric_is_conformal(x v:X):
 (∑i,∑j,lorentzMetric x i j*v i*v j)=(form flatEta v)/s x:=by
 unfold lorentzMetric form
 simp only [Matrix.diagonal_apply,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]
 rw [Finset.sum_div]
 apply Finset.sum_congr rfl
 intro i _
 ring

theorem signature_change(a x:X):lorentzChord a x=q a x-2*(x timeIx-a timeIx)^2:=by
 unfold lorentzChord q form
 have H(i:I):flatEta i*(x i-a i)^2=1*(x i-a i)^2-(if i=timeIx then 2*(x i-a i)^2 else 0):=by
    by_cases E:i=timeIx <;>simp [flatEta,E] <;>ring
 simp only [H,Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true]

def spatialSep(a x:E4):ℝ:=∑i:Fin 3,(x i.succ-a i.succ)^2
def spatialChord(a x:E4)(ρ z:ℝ)(ν ω:FiveSphere):ℝ:=
 spatialSep a x+ρ^2+z^2-2*ρ*z*cosAngle ω ν

/-- The actual ten-dimensional interval, not a five-dimensional
external chord with a separately postulated internal delay. -/
theorem actual_lorentzian_chord(a x:E4)(ρ z:ℝ)(ν ω:FiveSphere):
 lorentzChord (point a ρ ν) (point x z ω)=spatialChord a x ρ z ν ω-(x 0-a 0)^2:=by
 rw [signature_change,source_distance]
 change den (DInstantonProduct.A a x ρ) (ρ*cosAngle ω ν) z-2*(x 0-a 0)^2=_
 have H:(∑i:Fin 4,(x i-a i)^2)=dist a x^2:=BPSTDictionary.distance a x
 rw [Fin.sum_univ_succ] at H
 unfold den DInstantonProduct.A spatialChord spatialSep
 rw [←H];ring

lemma angular_gap_nonneg(a x:E4){ρ z:ℝ}(hρ:0<ρ)(hz:0<z)(ν ω:FiveSphere):0≤spatialChord a x ρ z ν ω:=by
 have C:cosAngle ω ν≤1:=(abs_le.mp (Product.angular_bound ν ω)).2
 have S:0≤spatialSep a x:=Finset.sum_nonneg (fun i _=>sq_nonneg _)
 unfold spatialChord
 nlinarith [sq_nonneg (ρ-z),mul_nonneg (mul_nonneg hρ.le hz.le) (sub_nonneg.mpr C)]

/-- The first future light-cone root in the local chord coordinate. -/
def arrival2(a x:E4)(ρ z:ℝ)(ν ω:FiveSphere):ℝ:=spatialChord a x ρ z ν ω
def arrival(a x:E4)(ρ z:ℝ)(ν ω:FiveSphere):ℝ:=Real.sqrt (arrival2 a x ρ z ν ω)

theorem true_future_root(a x:E4){ρ z:ℝ}(hρ:0<ρ)(hz:0<z)(ν ω:FiveSphere)
 (ht:0≤x 0-a 0):
 lorentzChord (point a ρ ν) (point x z ω)=0↔x 0-a 0=arrival a x ρ z ν ω:=by
 rw [actual_lorentzian_chord]
 have H:arrival a x ρ z ν ω^2=spatialChord a x ρ z ν ω:=Real.sq_sqrt (angular_gap_nonneg a x hρ hz ν ω)
 have E:0≤arrival a x ρ z ν ω:=Real.sqrt_nonneg _
 constructor
 · intro J
   nlinarith [sq_nonneg ((x 0-a 0)-arrival a x ρ z ν ω)]
 · intro J
   rw [J,H,sub_self]

/-- For the same external spatial separation, moving farther on the
actual internal sphere (smaller inner cosine) strictly delays the
future local light cone. -/
theorem internal_delay(a x:E4){ρ z:ℝ}(hρ:0<ρ)(hz:0<z)
 (ν ω₁ ω₂:FiveSphere)(h:cosAngle ω₂ ν<cosAngle ω₁ ν):
 arrival a x ρ z ν ω₁<arrival a x ρ z ν ω₂:=by
 unfold arrival arrival2
 apply Real.sqrt_lt_sqrt (angular_gap_nonneg a x hρ hz _ _)
 unfold spatialChord
 nlinarith [mul_pos (mul_pos hρ hz) (sub_pos.mpr h)]

/-- With positive root radius D the normal coordinate is a smooth
nondegenerate time coordinate near each of the two cones. -/
theorem noncoincident_root_jet {D t:ℝ}(hD:0<D)(ht:D^2=t^2):
 ∃u:ℝ,HasDerivAt (fun s:ℝ=>D^2-s^2) u t∧u≠0:=by
 have ht0:t≠0:=by intro T;rw [T,zero_pow (by norm_num)] at ht;nlinarith
 refine ⟨-2*t,?_,by positivity⟩
 convert ((hasDerivAt_id t).pow 2).const_sub (D^2) using 1 <;>simp <;>ring

def sourceScale(ρ z:ℝ):ℝ:=3/(2*π^5)*ρ^4*z^4
def physicalAnalytic(ρ z e q:ℝ):ℂ:=(sourceScale ρ z:ℂ)*analytic e q

theorem zero_time_source(a x:E4)(ρ z:ℝ)(ν ω:FiveSphere)(h:x 0=a 0):
 physicalAnalytic ρ z 0 (lorentzChord (point a ρ ν) (point x z ω))=
 ((3/(2*Real.pi^5)*green (point a ρ ν) (point x z ω):ℝ):ℂ):=by
 rw [signature_change,chart_green,source_distance]
 change physicalAnalytic ρ z 0 (den (DInstantonProduct.A a x ρ) (ρ*cosAngle ω ν) z-2*(x 0-a 0)^2)=_
 rw [h,sub_self]
 unfold physicalAnalytic sourceScale analytic
 push_cast
 ring

theorem normalized_lightcone_jump(ρ z:ℝ)(F:ChordTest):
 Tendsto (fun e:ℝ=>∫x:ℝ,F.f0 x*(physicalAnalytic ρ z e x).im) (𝓝[>] 0)
   (𝓝 (-(ρ^4*z^4)/(4*π^4)*F.f3 0)):=by
 have E:= (tested_lightcone_jump F).const_mul (sourceScale ρ z)
 have C:sourceScale ρ z*(-π/6*F.f3 0)= -(ρ^4*z^4)/(4*π^4)*F.f3 0:=by
    unfold sourceScale
    field_simp [Real.pi_ne_zero];ring
 rw [C] at E
 convert E using 1
 funext e
 rw [←integral_const_mul]
 apply integral_congr_ae
 filter_upwards with x
 simp [physicalAnalytic,Complex.mul_im]
 ring

#print axioms metric_is_conformal
#print axioms actual_lorentzian_chord
#print axioms true_future_root
#print axioms internal_delay
#print axioms noncoincident_root_jet
#print axioms zero_time_source
#print axioms normalized_lightcone_jump
end AdS5CFT4.Protected.TenGreen.Lorentzian
