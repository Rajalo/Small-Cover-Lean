import SmallCover

/-! Print the external premises and the representation contracts used in
the conditional lemmas. The corresponding proof statements are in Statements.lean. -/

#eval IO.println "Lemmas 2 and 33. Embedded boundary crossing rules and scalar work."
#print SmallCover.Draft.Ray.VerticalParity
#print SmallCover.Draft.Ray.PolygonParity
#print SmallCover.Draft.Ray.Run
#print SmallCover.Draft.Ray.bitCharge
#print SmallCover.Draft.Planar.calls
#print SmallCover.Draft.Planar.blockCost

#eval IO.println "Lemmas 5 and 38. Integer counting and sign enumeration."
#print SmallCover.Draft.Lattice.Counter
#print SmallCover.Draft.Lattice.fmBlock
#print SmallCover.Draft.Lattice.fmWidth
#print SmallCover.Draft.History.block

#eval IO.println "Lemma 9. Earlier optional route via subdivision."
#print SmallCover.Draft.Stars.Complex3.Valid
#print SmallCover.Draft.Stars.Subdivision
#print SmallCover.Draft.Stars.printerCost

#eval IO.println "Lemmas 17 through 19. Geometry, the ordinary single-plane operation and batch charges."
#print SmallCover.Draft.Clip.Collars
#print SmallCover.Draft.Clip.Surface
#print SmallCover.Draft.Clip.Position.Simplicial
#print SmallCover.Draft.Clip.Position.Embedded
#print SmallCover.Draft.Clip.Position.ordinary
#print SmallCover.Draft.Clip.Position.Marked
#print SmallCover.Draft.Clip.Position.Capper
#print SmallCover.Draft.Clip.batchCost

#eval IO.println "Lemmas 34 and 35. Planar support, exchange and the planar edge bound."
#print SmallCover.Draft.Exchange.PlanarResults
#print SmallCover.Draft.Exchange.Representation
#print SmallCover.Draft.Exchange.DualSupport
#print SmallCover.Draft.Exchange.DiscreteExchange
#print SmallCover.Draft.Density.AlmostEuler

#eval IO.println "Lemmas 36 and 38. Polygon overlay, model checking and pricing."
#print SmallCover.Draft.Grid.DistrictData.Diagram
#print SmallCover.Draft.Logic.LineOverlay
#print SmallCover.Draft.Logic.ModelChecking
#print SmallCover.Draft.Reuse.Template.charge

#eval IO.println "Boundary incidence conventions. The parity rules above follow from these input conditions."
#print SmallCover.Draft.Events.Triangulated
#print SmallCover.Draft.Ray.FaceIncidence
#print SmallCover.Draft.Ray.Boundary
#print SmallCover.Draft.Ray.EdgeIncidence
#print SmallCover.Draft.Reuse.proper
#print SmallCover.Draft.MeshInput.inside
#print SmallCover.Draft.MeshInput.preparation
#print SmallCover.Draft.MeshInput.overall
#print SmallCover.Draft.Logic.Presented
#print SmallCover.Draft.OverlayProof.verified

#eval IO.println "Theorem 31. Benchmarks, jobs, output records and growth rates."
#print SmallCover.Draft.Grid.Good
#print SmallCover.Draft.Scheme.boxes
#print SmallCover.Draft.Scheme.joined
#print SmallCover.Draft.Scheme.disco
#print SmallCover.Draft.Scheme.sound
#print SmallCover.Draft.Scheme.generated
#print SmallCover.Draft.Scheme.report
#print SmallCover.Draft.Scheme.Major
#print SmallCover.Draft.Scheme.dsTime
#print SmallCover.Draft.Scheme.scTime
#print SmallCover.Draft.Scheme.paramCost

#eval IO.println "Reduced 3D interfaces. Connectivity and cap records are now derived."
#print SmallCover.Draft.Stars.Complex3.Conforming
#print SmallCover.Draft.Stars.Refinement
#print SmallCover.Draft.Clip.Position.PairOutput
#print SmallCover.Draft.Clip.Position.Splitter
#print SmallCover.Draft.Clip.Position.PairOutput.common
#print SmallCover.Draft.Clip.Position.PairOutput.marked

#eval IO.println "One-sided interface derived below from closed-solid clipping."
#print SmallCover.Draft.Clip.Position.HalfClip
#print SmallCover.Draft.Clip.Position.acrossPlane
#print SmallCover.Draft.Clip.Position.cluster
#print SmallCover.Draft.Clip.Position.tagMin
#print SmallCover.Draft.Clip.Position.Halves.matchSet
#print SmallCover.Draft.Clip.Position.Halves.cut

#eval IO.println "Lemma 34 also follows from hypotheses on finite sets of clean representatives."
#print SmallCover.Draft.Scheme.MarkedRepresentation
#print SmallCover.Draft.Scheme.FiniteSupport

#eval IO.println "Lemma 5. Fixed-dimensional lattice points."
#print SmallCover.Draft.Lattice.polytope
#print SmallCover.Draft.Lattice.bounded
#print SmallCover.Draft.Lattice.lattice
#print SmallCover.Draft.Lattice.Barvinok
#print SmallCover.Draft.Lattice.system
#print SmallCover.Draft.Lattice.Barvinok.counter

#eval IO.println "Lemma 9. Direct rational construction."
#print SmallCover.Draft.Stars.Fans.marked
#print SmallCover.Draft.Stars.Fans.output
#print SmallCover.Draft.Stars.Fans.scan
#print SmallCover.Draft.Stars.Fans.triangulate
#print SmallCover.Draft.Stars.Fans.totalTime
#print SmallCover.Draft.Stars.Fans.totalSize

#eval IO.println "Theorem 8. Value gap and output assumptions."
#print SmallCover.Draft.Stars.Transfer.LinearRegion
#print SmallCover.Draft.Stars.Transfer.PolyJob
#print SmallCover.Draft.Stars.Transfer.PolyJobs
#print SmallCover.Draft.Stars.Transfer.Domain
#print SmallCover.Draft.Stars.Transfer.target
#print SmallCover.Draft.Stars.Transfer.source
#print SmallCover.Draft.Stars.Transfer.threshold

#eval IO.println "Lemma 17. Single-shell mathematics and closed triangle-list clipping."
#print SmallCover.Draft.Clip.Position.Raw.flat
#print SmallCover.Draft.Clip.Position.Raw.Sheet
#print SmallCover.Draft.Clip.Position.Raw.Sides
#print SmallCover.Draft.Clip.Position.Raw.Separation
#print SmallCover.Draft.Clip.Position.Raw.Divergence
#print SmallCover.Draft.Clip.Position.Raw.productAt
#print SmallCover.Draft.Clip.Position.Raw.Answer
#print SmallCover.Draft.Clip.Position.Raw.crossed
#print SmallCover.Draft.Clip.Position.Raw.ClosedClip
#print SmallCover.Draft.Clip.Position.Raw.Trimmed
#print SmallCover.Draft.Clip.Position.Raw.Routine

#eval IO.println "Theorem 13. Input and cost conventions."
#print SmallCover.Draft.Clip.Position.Raw.input
#print SmallCover.Draft.Clip.Position.Raw.warm
#print SmallCover.Draft.Clip.Position.Raw.budget

#eval IO.println "Lemma 34. Polygon convention, unit overlay, exchange and support."
#print SmallCover.Draft.Scheme.Citations.Polygon
#print SmallCover.Draft.Scheme.Citations.unitPiece
#print SmallCover.Draft.Scheme.Citations.contracts
#print SmallCover.Draft.Scheme.Citations.SimpleRegion
#print SmallCover.Draft.Scheme.Citations.passes
#print SmallCover.Draft.Scheme.Citations.Proper
#print SmallCover.Draft.Scheme.Citations.Weak
#print SmallCover.Draft.Scheme.Citations.UnitOverlay
#print SmallCover.Draft.Scheme.Citations.ExchangeInput
#print SmallCover.Draft.Scheme.Citations.Lines
#print SmallCover.Draft.Scheme.Citations.SquareSupport

#eval IO.println "Lemma 36. Fixed class of binary structures."
#print SmallCover.Draft.Logic.Stretch.Point
#print SmallCover.Draft.Logic.Stretch.Arc
#print SmallCover.Draft.Logic.Stretch.Route
#print SmallCover.Draft.Logic.Stretch.Model
#print SmallCover.Draft.Logic.Stretch.cap
#print SmallCover.Draft.Logic.Stretch.bound
#print SmallCover.Draft.Logic.Stretch.Sparse
#print SmallCover.Draft.Logic.Stretch.Labels
#print SmallCover.Draft.Logic.Stretch.chain
#print SmallCover.Draft.Logic.Stretch.sentence
#print SmallCover.Draft.Logic.Stretch.FixedClass
#print SmallCover.Draft.Logic.Stretch.FixedClass.prepare
#print SmallCover.Draft.Logic.Stretch.FixedClass.factor

#eval IO.println "Section claims, cost conventions and cited mathematical inputs"
#print SmallCover.Draft.Vegas.admissible
#print SmallCover.Draft.Vegas.done
#print SmallCover.Draft.Vegas.output
#print SmallCover.Draft.Vegas.bill
#print SmallCover.Draft.Vegas.Correct
#print SmallCover.Draft.Vegas.Guarantee
#print SmallCover.Draft.Panels.View.words
#print SmallCover.Draft.Panels.View.arrays
#print SmallCover.Draft.Panels.View.releaseCost
#print SmallCover.Draft.Panels.View.Listing
#print SmallCover.Draft.Mesh.Hardness.CoverToPartition
#print SmallCover.Draft.Mesh.Hardness.reducesClique
#print SmallCover.Draft.Mesh.Hardness.testsClique
#print SmallCover.Draft.Mesh.Hardness.Conclusion
#print SmallCover.Draft.Mesh.Hardness.excludesScheme
#print SmallCover.Draft.Mesh.Hardness.approximates
#print SmallCover.Draft.Scheme.Citations.IntersectionSupport
#print SmallCover.Draft.Scheme.Citations.ConnectedClaim
#print SmallCover.Draft.Scheme.Citations.DisconnectedClaim
#print SmallCover.Draft.Panels.Connectivity
#print SmallCover.Draft.Panels.View.Representation
#print SmallCover.Draft.Panels.Scratch.peak
#print SmallCover.Draft.Panels.Scratch.work
#print SmallCover.Draft.Material.Poly
#print SmallCover.Draft.Material.Piece
#print SmallCover.Draft.Material.Group
#print SmallCover.Draft.Material.GridOutput
#print SmallCover.Draft.Material.DiscoOutput
#print SmallCover.Draft.Material.ConnectedOutput
