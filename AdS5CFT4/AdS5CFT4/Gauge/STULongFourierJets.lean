import AdS5CFT4.Gauge.STULongStaticJets
/-! True all-coordinate first and second complex Fourier field jets.
A real perturbation is obtained by its real part (and independently
imaginary part); there is no use of a complex Lorentzian metric.
The full Fourier coefficient carries two radial jets. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex Set
open scoped BigOperators
abbrev CV:=N→ℂ
abbrev CM:=N→N→ℂ
def fGrad(s k f fp:ℂ)(a:N):ℂ:=if a=0 then s*f else if a=1 then fp else Complex.I*k*f
def fHess(s k f fp fpp:ℂ)(a b:N):ℂ:=
  if a=0 then s*fGrad s k f fp b else if a=1 then fGrad s k fp fpp b
  else Complex.I*k*fGrad s k f fp b
theorem f_sym(s k f fp fpp:ℂ)(a b:N):fHess s k f fp fpp a b=fHess s k f fp fpp b a:=by
  fin_cases a <;>fin_cases b <;>norm_num [fHess,fGrad] <;>ring
def fieldPartial(f:ℝ→ℝ→ℝ→ℂ)(a:N)(t r l:ℝ):ℂ:=
  if a=0 then deriv (fun t=>f t r l) t else if a=1 then deriv (fun r=>f t r l) r else deriv (f t r) l
theorem true_Fourier_first(s k:ℂ)(f df:ℝ→ℂ)(t r l:ℝ)
    (R:HasDerivAt f (df r) r)(a:N):
    fieldPartial (wave s k f) a t r l=phase s k t l*fGrad s k (f r) (df r) a:=by
  fin_cases a <;>norm_num [fieldPartial,fGrad]
  · rw [(time_jet s k f t r l).deriv]; unfold wave;ring
  · exact (radial_jet s k R t l).deriv
  · rw [(space_jet s k f t r l).deriv];unfold wave;ring
theorem actual_Fourier_first_field(s k:ℂ)(f df:ℝ→ℂ)(R:∀r,HasDerivAt f (df r) r)(a:N):
    fieldPartial (wave s k f) a = wave s k (fun r=>fGrad s k (f r) (df r) a):=by
  funext t r l;exact true_Fourier_first s k f df t r l (R r) a
theorem fGrad_jet(s k:ℂ)(f df ddf:ℝ→ℂ){r:ℝ}(R:HasDerivAt f (df r) r)(S:HasDerivAt df (ddf r) r)(b:N):
    HasDerivAt (fun r=>fGrad s k (f r) (df r) b) (fGrad s k (df r) (ddf r) b) r:=by
  fin_cases b <;>norm_num [fGrad]
  · exact R.const_mul s
  · exact S
  · exact R.const_mul (Complex.I*k)
theorem fHess_grad(s k f fp fpp:ℂ)(a b:N):
    fGrad s k (fGrad s k f fp b) (fGrad s k fp fpp b) a=fHess s k f fp fpp a b:=by
  fin_cases a <;>norm_num [fGrad,fHess]
theorem true_Fourier_second(s k:ℂ)(f df ddf:ℝ→ℂ)(t r l:ℝ)
    (R:∀r,HasDerivAt f (df r) r)(S:∀r,HasDerivAt df (ddf r) r)(a b:N):
    fieldPartial (fieldPartial (wave s k f) b) a t r l=
      phase s k t l*fHess s k (f r) (df r) (ddf r) a b:=by
  rw [actual_Fourier_first_field s k f df R b]
  rw [true_Fourier_first s k (fun r=>fGrad s k (f r) (df r) b)
      (fun r=>fGrad s k (df r) (ddf r) b) t r l (fGrad_jet s k f df ddf (R r) (S r) b) a]
  rw [fHess_grad]
structure ModeJet where
  val : ℂ
  dr : ℂ
  drr : ℂ
def rePertJet(s k:ℂ)(T V0 W:ModeJet):PertJet where
  T1:=fun a=>(fGrad s k T.val T.dr a).re
  V1:=fun a=>(fGrad s k V0.val V0.dr a).re
  W1:=fun a=>(fGrad s k W.val W.dr a).re
  T2:=fun a b=>(fHess s k T.val T.dr T.drr a b).re
  V2:=fun a b=>(fHess s k V0.val V0.dr V0.drr a b).re
  W2:=fun a b=>(fHess s k W.val W.dr W.drr a b).re
  symT:=by intro a b;rw [f_sym s k T.val T.dr T.drr a b]
  symV:=by intro a b;rw [f_sym s k V0.val V0.dr V0.drr a b]
  symW:=by intro a b;rw [f_sym s k W.val W.dr W.drr a b]
def imPertJet(s k:ℂ)(T V0 W:ModeJet):PertJet where
  T1:=fun a=>(fGrad s k T.val T.dr a).im
  V1:=fun a=>(fGrad s k V0.val V0.dr a).im
  W1:=fun a=>(fGrad s k W.val W.dr a).im
  T2:=fun a b=>(fHess s k T.val T.dr T.drr a b).im
  V2:=fun a b=>(fHess s k V0.val V0.dr V0.drr a b).im
  W2:=fun a b=>(fHess s k W.val W.dr W.drr a b).im
  symT:=by intro a b;rw [f_sym s k T.val T.dr T.drr a b]
  symV:=by intro a b;rw [f_sym s k V0.val V0.dr V0.drr a b]
  symW:=by intro a b;rw [f_sym s k W.val W.dr W.drr a b]
def valPert (R:ℂ→ℝ)(T V0 W:ModeJet):Pert where
  tt:=R T.val
  tz:=R V0.val
  zz:=R W.val
  db:=0
  dx:=0
  dt:=0
  dr:=0
  dz:=0
#print axioms true_Fourier_first
#print axioms true_Fourier_second
end AdS5CFT4.Gauge.STULongDual
