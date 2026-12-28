import AdS5CFT4.Protected.HiddenTen22ppFirstShellLog
import AdS5CFT4.Protected.HiddenTenUnequalEulerSeries
/-! Real higher log rows of the 22pp seed without recovering the
large old all-spin dependency tree. The same physical Mellin
density is used, now at arbitrary s=4+2j≥2p. On t=r+2freq the
positive Gamma product reduces to the already independently
checked mixed Fourier/Euler kernel. -/
noncomputable section
namespace AdS5CFT4.Protected.HiddenTen.PairShell
open Complex MeasureTheory Filter Set
open scoped Topology
open AdS5CFT4.Protected.HiddenTen AdS5CFT4.Protected.HiddenTen.ThreeRow
open AdS5CFT4.SUSY.BetaContour AdS5CFT4.SUSY.Hahn AdS5CFT4.SUSY.StrongIntegrated
open AdS5CFT4.Perturbative.Sphere
open AdS4CFT3.MellinContactDoubleFourier
def lineAt(r:ℕ)(y:ℝ):ℂ:=(r:ℂ)+2*freq y

lemma arbitrary_cross(r j:ℕ)(y:ℝ):
 crossed r (4+2*(j:ℂ)) (lineAt r y)=(pair ((j:ℝ)+2) 2 y)^2:=by
 unfold crossed lineAt pair
 push_cast
 rw [show ((r:ℂ)+4-(r+2*freq y))/2=2-freq y by ring,
     show (4+2*(j:ℂ)+(r+2*freq y)-r)/2=(j:ℂ)+2+freq y by ring]
 ring
lemma arbitrary_amp(r j:ℕ)(y:ℝ):
 amp r (4+2*(j:ℂ)) (lineAt r y)=1/(8*((j:ℂ)+1)*((j:ℂ)+1+freq y)*(1-freq y)):=by
 unfold amp lineAt;congr 1;ring

theorem actual_arbitrary_kernel(r j:ℕ)(y:ℝ):
 crossed r (4+2*(j:ℂ)) (lineAt r y)*amp r (4+2*(j:ℂ)) (lineAt r y)=
  pair ((j:ℝ)+2) 2 y*pair ((j:ℝ)+1) 1 y/(8*((j:ℂ)+1)):=by
 rw [arbitrary_cross,arbitrary_amp,pow_two]
 have H:=shift_pair (a:=(j:ℝ)+1) (b:=1) (by positivity) (by norm_num) y
 norm_num at H
 rw [show (j:ℝ)+1+1=(j:ℝ)+2 by ring] at H
 nth_rw 2 [H]
 push_cast
 have J:8*((j:ℂ)+1)≠0:=by exact_mod_cast (show 8*((j:ℝ)+1)≠0 by positivity)
 have K:((j:ℂ)+1+freq y)≠0:=by simpa only [Complex.ofReal_add,Complex.ofReal_natCast,Complex.ofReal_one] using plus_ne ((j:ℝ)+1) (by positivity) y
 exact cancel_pair _ _ _ _ _ K (minus_ne 1 (by norm_num) y) J

def outerResidue(r j:ℕ):ℂ:=(-1:ℂ)^j*(-1:ℂ)^(j-r)/(j.factorial*(j-r).factorial)
theorem actual_arbitrary_outer{r j:ℕ}(R:r≤j):
 Tendsto (fun w:ℂ=>w^2*Gamma (w-(j:ℂ))*Gamma (w-(j-r:ℂ))) (𝓝[≠] 0) (𝓝 (outerResidue r j)):=by
 have H:=gamma_pole j
 have J:=gamma_pole (j-r)
 have E:=H.mul J
 unfold outerResidue
 rw [show (-1:ℂ)^j*(-1:ℂ)^(j-r)/(j.factorial*(j-r).factorial)=
    ((-1:ℂ)^j/j.factorial)*((-1:ℂ)^(j-r)/(j-r).factorial) by ring]
 apply E.congr'
 filter_upwards with w
 unfold puncturedGamma
 rw [Nat.cast_sub R,show w^2=w*w by ring]
 ring

def shellScale(r j:ℕ):ℝ:=
 -((-1:ℝ)^j*(-1:ℝ)^(j-r)/(j.factorial*(j-r).factorial))*
   4*((r:ℝ)+2)/r.factorial/(8*((j:ℝ)+1))*
   Real.Gamma ((j:ℝ)+4)*Real.Gamma ((j:ℝ)+2)
def rawPairRow(r j:ℕ)(V:ℝ):ℂ:=
 -outerResidue r j*(4*((r:ℂ)+2)/r.factorial)*Complex.exp (((-2:ℝ)*Real.log V:ℝ):ℂ)*
  ∫y,phase y (Real.log V)*(crossed r (4+2*(j:ℂ)) (lineAt r y)*amp r (4+2*(j:ℂ)) (lineAt r y))

theorem arbitrary_row_glue(r j:ℕ){V:ℝ}(v:0<V):
 rawPairRow r j V=((shellScale r j*(∫x,unequalEuler (j+3) (j+3) (j+4) V x):ℝ):ℂ):=by
 unfold rawPairRow
 simp_rw [actual_arbitrary_kernel]
 have F(y:ℝ):phase y (Real.log V)*(pair ((j:ℝ)+2) 2 y*pair ((j:ℝ)+1) 1 y/(8*((j:ℂ)+1)))=
   phase y (Real.log V)*(pair ((j:ℝ)+2) 2 y*pair ((j:ℝ)+1) 1 y)/(8*((j:ℂ)+1)):=by ring
 simp_rw [F]
 rw [integral_div]
 have H:=unequal_glued ((j:ℝ)+2) 2 ((j:ℝ)+1) 1 (by positivity) (by norm_num) (by positivity) (by norm_num)
   (j+3) (j+3) (j+4) (by push_cast;ring) (by push_cast;ring) (by push_cast;ring) v
 have E:(∫y,phase y (Real.log V)*(pair ((j:ℝ)+2) 2 y*pair ((j:ℝ)+1) 1 y))=
   mixed4 ((j:ℝ)+2) 2 ((j:ℝ)+1) 1 (Real.log V):=by
   unfold mixed4;simp_rw [mul_assoc]
 rw [E]
 have E1:(j:ℝ)+2+2=(j:ℝ)+4:=by ring
 have E2:(j:ℝ)+1+1=(j:ℝ)+2:=by ring
 rw [E1,E2] at H
 unfold shellScale outerResidue
 push_cast at H ⊢
 linear_combination (-((-1:ℂ)^j*(-1:ℂ)^(j-r)/(j.factorial*(j-r).factorial))*
    4*((r:ℂ)+2)/r.factorial/(8*((j:ℂ)+1)))*H

def rowCoef(r j m:ℕ):ℝ:=shellScale r j*genericCoef (j+3) (j+3) (j+3) m
theorem actual_arbitrary_row_series(r j:ℕ){z:ℝ}(Z:0≤z)(D:z<1):
 HasSum (fun m=>z^m*rowCoef r j m) (rawPairRow r j (1-z)).re:=by
 rw [arbitrary_row_glue r j (by linarith:0<1-z),Complex.ofReal_re]
 apply ((generic_series (j+3) (j+3) (j+3) (by omega) (by omega) Z D).mul_left (shellScale r j)).congr_fun
 intro m;unfold rowCoef
 ring

#print axioms actual_arbitrary_outer
#print axioms arbitrary_row_glue
#print axioms actual_arbitrary_row_series
end AdS5CFT4.Protected.HiddenTen.PairShell
