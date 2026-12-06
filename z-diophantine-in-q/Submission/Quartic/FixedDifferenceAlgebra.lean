/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Mathlib.Tactic.LinearCombination

/-! Polynomial identities for the v18 fixed-difference chart. We keep all
identities denominator-free here. The witnesses for `linear_combination`
are the integer polynomial quotients by `b² - a³ + a*d` of the residuals
specified in Brox's `check_fixed_difference_chart.py`. -/
namespace Quartic.FixedDifference

variable {K : Type*} [CommRing K]
variable (a b d S T : K)

def plus : K := a^2+d
def minus : K := a^2-d
def disc : K := d^2+6*a^2*d-3*a^4

def Lf : K := 2*b*d*(a*T-b)
def Lg : K := 2*b*d*(a*S+b)
def Qf : K := a*plus a d*S*T+b*plus a d*S-b*minus a d*T+4*a^2*d
def Qg : K := -(a*plus a d*S*T)-b*minus a d*S+b*plus a d*T-4*a^2*d

def phi : K := a*S^2*T^2-minus a d*(S^2+T^2)+2*plus a d*S*T+4*a*d
def Nf : K := -(plus a d*S)+minus a d*T-b*S^2-a*S^2*T
def Ng : K := plus a d*T-minus a d*S-b*T^2+a*S*T^2

def z : K := a*S*T+b*(S-T)+d

def R (f g : K) : K := d^2*f*g+a*d*(f+g)+z a b d S T

theorem first (hb : b^2 = a^3-a*d) :
    (a*T-b)*Nf a b d S T-Qf a b d S T = -a*phi a d S T := by
  unfold Nf Qf phi plus minus
  linear_combination S^2*hb

theorem second (hb : b^2 = a^3-a*d) :
    (a*S+b)*Ng a b d S T-Qg a b d S T = a*phi a d S T := by
  unfold Ng Qg phi plus minus
  linear_combination -T^2*hb

theorem compatibility (hb : b^2 = a^3-a*d) :
    Nf a b d S T*Ng a b d S T+2*a*b*(Nf a b d S T+Ng a b d S T)+
      4*b^2*z a b d S T = (minus a d-a*S*T-b*(S-T))*phi a d S T := by
  unfold Nf Ng z phi plus minus
  linear_combination (S^2*T^2+4*d-4*b*T+4*b*S-2*a*T^2+4*a*S*T-2*a*S^2)*hb

theorem curve_f (hb : b^2 = a^3-a*d) :
    a*d*(Nf a b d S T)^2+2*a*b*d*S^2*Nf a b d S T-4*a*b^2*d^2 =
      d*(a^2*S^2-b^2)*phi a d S T := by
  unfold Nf phi plus minus
  linear_combination (d^2*T^2+2*d^2*S*T+d^2*S^2+a*d*S^2*T^2-a*d*S^4-
    a^2*d*T^2+2*a^2*d*S*T-a^2*d*S^2)*hb

theorem curve_g (hb : b^2 = a^3-a*d) :
    a*d*(Ng a b d S T)^2+2*a*b*d*T^2*Ng a b d S T-4*a*b^2*d^2 =
      d*(a^2*T^2-b^2)*phi a d S T := by
  unfold Ng phi plus minus
  linear_combination (d^2*T^2+2*d^2*S*T+d^2*S^2-a*d*T^4+a*d*S^2*T^2-
    a^2*d*T^2+2*a^2*d*S*T-a^2*d*S^2)*hb

theorem translation_x (hb : b^2 = a^3-a*d) :
    Nf a b d S T*Ng a b d S T*(a*S+b)^2-a*(2*b*d-a*Nf a b d S T)^2 =
      -(a*S+b)^2*z a b d S T*phi a d S T := by
  unfold Nf Ng z phi plus minus
  linear_combination (b^2*S^2*T^2+2*a*b*S^3*T^2-4*a*b*d*T+4*a*b*d*S+
    a^2*S^4*T^2-a^2*d*T^2-2*a^2*d*S*T+3*a^2*d*S^2-2*a^2*b*S*T^2+
    2*a^2*b*S^2*T-3*a^3*S^2*T^2+4*a^3*S^3*T-a^3*S^4+a^4*T^2-
    2*a^4*S*T+a^4*S^2)*hb

theorem translation_y (hb : b^2 = a^3-a*d) :
    (a*T-b)*Nf a b d S T+(a*S+b)*Ng a b d S T = 2*b*d*(S+T) := by
  unfold Nf Ng plus minus
  linear_combination (S^2-T^2)*hb

private theorem elim (hb : b^2 = a^3-a*d) :
    d^2*Qf a b d S T*Qg a b d S T+
      a*d*(Qf a b d S T*Lg a b d S+Qg a b d S T*Lf a b d T)+
      z a b d S T*Lf a b d T*Lg a b d S = -a*d^2*disc a d*phi a d S T := by
  unfold Qf Qg Lf Lg z disc phi plus minus
  linear_combination (d^4*T^2+2*d^4*S*T+d^4*S^2-4*b^2*d^3+4*b^3*d^2*T-
    4*b^3*d^2*S+4*a*d^4-4*a*b^2*d^2*T^2+4*a*b^2*d^2*S*T-4*a*b^2*d^2*S^2+
    6*a^2*d^3*T^2+8*a^2*d^3*S*T+6*a^2*d^3*S^2+4*a^3*d^2*S^2*T^2+
    12*a^3*d^3-3*a^4*d^2*T^2+6*a^4*d^2*S*T-3*a^4*d^2*S^2)*hb

/-- Elimination without dividing by either leading coefficient. -/
theorem master (hb : b^2 = a^3-a*d) (f g : K) :
    let rf := Lf a b d T*f-Qf a b d S T
    let rg := Lg a b d S*g-Qg a b d S T
    Lf a b d T*Lg a b d S*R a b d S T f g =
      d^2*rf*rg+(a*d*Lg a b d S+d^2*Qg a b d S T)*rf+
        (a*d*Lf a b d T+d^2*Qf a b d S T)*rg-a*d^2*disc a d*phi a d S T := by
  dsimp only [R]
  linear_combination elim a b d S T hb

end Quartic.FixedDifference
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
