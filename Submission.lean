import Submission.GiraudinFamily

/-- Giraudin's power saving for every sufficiently large configuration size. -/
theorem Race.bound : BigOSpeedrun.HeilbronnTriangle.Bound ((1 : ℚ) / 177022) :=
  Heilbronn.Giraudin.giraudin_bound

#print axioms Race.bound
